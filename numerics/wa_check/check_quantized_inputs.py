"""Exact check of Theorem 12 (linear cascades with quantized inputs, noise-aware target).

Exact rational weight-tree and activation-tree enumeration checks matrix order
by ALL principal minors, not by traces or floating eigenvalues alone. NumPy is
used for object matrix multiplication and a separate randomized identity suite.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import argparse
import hashlib
import json
import platform
import random
import time
import numpy as np

HERE = Path(__file__).resolve().parent


def matrix(rows):
    return np.array([[F(x) for x in row] for row in rows], dtype=object)


def zero(r, c):
    return np.full((r, c), F(0), dtype=object)


def eye(d):
    a = zero(d, d)
    for i in range(d):
        a[i, i] = F(1)
    return a


def gram(a):
    return a @ a.T


def inverse(a):
    n = len(a)
    aug = np.concatenate([a.copy(), eye(n)], axis=1)
    for j in range(n):
        k = next((k for k in range(j, n) if aug[k, j]), None)
        if k is None:
            raise ValueError('singular')
        aug[[j, k]] = aug[[k, j]]
        aug[j] = aug[j] / aug[j, j]
        for k in range(n):
            if k != j:
                aug[k] -= aug[k, j] * aug[j]
    return aug[:, n:]


def determinant(a):
    a = a.copy()
    out = F(1)
    for j in range(len(a)):
        k = next((k for k in range(j, len(a)) if a[k, j]), None)
        if k is None:
            return F(0)
        if k != j:
            a[[j, k]] = a[[k, j]]
            out = -out
        pivot = a[j, j]
        out *= pivot
        for k in range(j + 1, len(a)):
            a[k] -= (a[k, j] / pivot) * a[j]
    return out


def psd(a):
    assert np.array_equal(a, a.T)
    # Exact PSD criterion: every principal minor, not just the leading ones.
    for k in range(1, len(a) + 1):
        for ids in combinations(range(len(a)), k):
            if determinant(a[np.ix_(ids, ids)]) < 0:
                return False
    return True


def pinv_psd(a):
    # Exact rank factorization: A=C A_PP^-1 C^T; compute Moore-Penrose inverse.
    pivots = []
    for j in range(len(a)):
        ids = pivots + [j]
        if determinant(a[np.ix_(ids, ids)]) != 0:
            pivots = ids
    if not pivots:
        return zero(*a.shape)
    c = a[:, pivots]
    gi = inverse(c.T @ c)
    out = c @ gi @ a[np.ix_(pivots, pivots)] @ gi @ c.T
    assert np.array_equal(a @ out @ a, a)
    assert np.array_equal(out @ a @ out, out)
    assert np.array_equal(a @ out, (a @ out).T)
    return out


def dump_matrix(a):
    return [[str(x) for x in row] for row in a]


def rational_random(rng, r, c, denominator=4):
    return matrix([[F(rng.randint(-3, 3), denominator) for _ in range(c)] for _ in range(r)])


def signed_noise(d, n, mode, layer):
    if mode == 'zero':
        return [(F(1), zero(d, n))]
    amplitude = F(1, 1000000) if mode == 'near_zero' else F(1, 5)
    # Correlations across channels AND sample columns, nonuniform variances.
    b = matrix([[amplitude * (1 + j % 2) * (-1 if (i+j+layer) % 2 else 1)
                 if i == layer % d or mode == 'dense_rank_one' else F(0)
                 for j in range(n)] for i in range(d)])
    return [(F(1, 2), b), (F(1, 2), -b)]


def covariance(law):
    out = zero(law[0][1].shape[0], law[0][1].shape[0])
    for p, a in law:
        out += p * gram(a)
    return out


def actual_moments(nodes, noise, teacher):
    d, n = teacher.shape
    c, g, mean = zero(d, d), zero(d, d), zero(d, n)
    realized = []
    for weight_prob, zbar, kxi, paths, history in nodes:
        conditional_g = zero(d, d)
        conditional_mean = zero(d, n)
        current = []
        for p, z in paths:
            for q, innov in noise:
                m = z + innov
                pq = p*q
                current.append((pq, m))
                conditional_g += pq * gram(m)
                conditional_mean += pq * m
                c += weight_prob*pq * gram(teacher-m)
        expected_s = gram(zbar) + kxi + covariance(noise)
        assert np.array_equal(conditional_mean, zbar)
        assert np.array_equal(conditional_g, expected_s)
        g += weight_prob * conditional_g
        mean += weight_prob * conditional_mean
        realized.append(current)
    return c, g, mean, realized


def exact_case(widths, n, mode, schedule, seed, nonuniform):
    rng = random.Random(seed)
    x = rational_random(rng, widths[0], n)
    weights = [rational_random(rng, b, a) for a, b in zip(widths, widths[1:])]
    errors = [rational_random(rng, b, a, 20) for a, b in zip(widths, widths[1:])]
    noises = [signed_noise(d, n, mode, l) for l, d in enumerate(widths)]
    nodes = {s: [(F(1), x.copy(), zero(widths[0], widths[0]), [(F(1), x.copy())], ())]
             for s in ['base', 'joint']}
    teacher = x
    previous = None
    observations = []
    singular = 0
    for l, d in enumerate(widths):
        moments, realized = {}, {}
        for s in nodes:
            c, g, mean, realized[s] = actual_moments(nodes[s], noises[l], teacher)
            moments[s] = (c, g, mean)
        cb, gb, meanb = moments['base']
        cc, gc, _ = moments['joint']
        assert np.array_equal(meanb, teacher)
        assert np.array_equal(gb, gram(teacher)+cb)
        assert psd(cb-cc), ('error matrix order', widths, n, mode, schedule, l)
        assert psd(gb-gc), ('input matrix order', widths, n, mode, schedule, l)
        if previous:
            old, w, b, alpha, r_gain, b_gain = previous
            psi = lambda t: b @ t @ b.T
            kn = covariance(noises[l])
            pcb, pgb, _ = old['base']
            pcc, pgc, _ = old['joint']
            assert np.array_equal(cb, w@pcb@w.T + psi(pgb) + kn)
            assert np.array_equal(gb, w@pgb@w.T + psi(pgb) + kn)
            assert np.array_equal(cc, w@pcc@w.T + psi(pgc) + kn - r_gain)
            assert np.array_equal(gc, w@((1-alpha)*pgc + alpha*gram(old['teacher']))@w.T
                                  + psi(pgc) + kn - b_gain)
        observations.append({'layer':l+1, 'min_eigen_C_gap':float(np.linalg.eigvalsh(np.array(cb-cc,dtype=float)).min()),
                             'min_eigen_G_gap':float(np.linalg.eigvalsh(np.array(gb-gc,dtype=float)).min()),
                             'matrix_PSD_exact':True, 'base_unbiased_exact':True})
        if l == len(widths)-1:
            break
        w, err, alpha = weights[l], errors[l], schedule[l]
        nxt = {s: [] for s in nodes}
        r_gain = zero(widths[l+1], widths[l+1])
        b_gain = r_gain.copy()
        for s in nodes:
            for node, noise_paths in zip(nodes[s], realized[s]):
                p, zbar, kxi, paths, history = node
                k = kxi + covariance(noises[l])
                smat = gram(zbar)+k
                if determinant(smat) == 0:
                    singular += 1
                star = w @ teacher @ zbar.T @ pinv_psd(smat)
                target = w if s == 'base' else (1-alpha)*w+alpha*star
                y = w @ teacher
                q = lambda v: gram(y-v@zbar) + v@k@v.T
                qstar = gram(y) - star@smat@star.T
                assert np.array_equal(q(star), qstar)
                assert np.array_equal(q(target), qstar+(target-star)@smat@(target-star).T)
                assert psd(gram(y)-star@smat@star.T)
                if s == 'joint':
                    rg = alpha*(2-alpha)*(w-star)@smat@(w-star).T
                    bg = (1-alpha)*w@smat@w.T + alpha*gram(y) - target@smat@target.T
                    assert np.array_equal(q(w)-q(target), rg)
                    assert psd(rg) and psd(bg)
                    r_gain += p*rg
                    b_gain += p*bg
                # A history-dependent change of higher moments preserves Ψ(T)=B T B^T.
                law = [(F(1,2), -err), (F(1,2), err)]
                if nonuniform and (sum(history) % 2 == 0):
                    law = [(F(3,4), zero(*err.shape)), (F(1,8), -2*err), (F(1,8), 2*err)]
                assert np.array_equal(sum((q0*e for q0,e in law), zero(*err.shape)), zero(*err.shape))
                for j, (q0, e) in enumerate(law):
                    quant = target+e
                    nxt[s].append((p*q0, quant@zbar, quant@k@quant.T,
                                   [(pn, quant@m) for pn,m in noise_paths], history+(j,)))
        moments['teacher'] = teacher.copy()
        previous = moments, w, err, alpha, r_gain, b_gain
        teacher = w @ teacher
        nodes = nxt
    return {'widths':widths, 'samples':n, 'noise':mode, 'alpha':list(map(str,schedule)),
            'history_dependent_higher_moments':nonuniform, 'singular_S_encounters':singular,
            'checks':observations, 'final_base_C':dump_matrix(cb), 'final_joint_C':dump_matrix(cc)}


def float_identities(count=600):
    rng = np.random.default_rng(20261012)
    errors = []
    margins = []
    for trial in range(count):
        d, n, out = (int(rng.integers(1, 7)), int(rng.integers(1, 8)), int(rng.integers(1, 5)))
        z = rng.normal(size=(d,n))
        if trial % 3 == 0:
            z[-1] = 0
        x, w, v = rng.normal(size=(d,n)), rng.normal(size=(out,d)), rng.normal(size=(out,d))
        r = trial % (d+1)
        b = rng.normal(size=(d,r)) * (1e-6 if trial % 5 == 0 else .2)
        aug = np.concatenate([z,b],axis=1)
        k, smat, y = b@b.T, aug@aug.T, w@x
        # Solve using augmented SVD, avoiding squaring the condition number.
        star = np.concatenate([y,np.zeros((out,r))],axis=1) @ np.linalg.pinv(aug,rcond=1e-14)
        q = lambda a: (y-a@z)@(y-a@z).T + a@k@a.T
        reference = y@y.T - star@smat@star.T + (v-star)@smat@(v-star).T
        scale = max(1.,np.linalg.norm(q(v)),np.linalg.norm(reference))
        # Form products against the factor in ill-conditioned cases.
        residual = np.linalg.norm(q(v)-reference)/scale
        # Gram multiplication can lose accuracy for very large V*, so use
        # factor products for the independently checked stable identity too.
        hstar = (star@aug)@(star@aug).T
        rhs_stable = y@y.T-hstar+((v-star)@aug)@((v-star)@aug).T
        stable_error = np.linalg.norm(q(v)-rhs_stable)/max(1.,np.linalg.norm(q(v)))
        assert stable_error < 2e-7, (trial, stable_error)
        errors.append({'direct_normalized':float(residual),'factor_normalized':float(stable_error)})
        for alpha in [0.,.1,.25,.5,.75,1.]:
            va=(1-alpha)*w+alpha*star
            qgap=q(w)-q(va)
            hgap=(1-alpha)*(w@aug)@(w@aug).T+alpha*y@y.T-(va@aug)@(va@aug).T
            for gap in [qgap,hgap,y@y.T-hstar]:
                m=float(np.linalg.eigvalsh((gap+gap.T)/2).min())
                bound=2e-7*max(1.,np.linalg.norm(q(w)),np.linalg.norm(y@y.T))
                assert m >= -bound, (trial,alpha,m,bound)
                margins.append(m)
    return {'random_shapes':count,'strengths':[0,.1,.25,.5,.75,1],
            'max_stable_relative_identity_error':max(x['factor_normalized'] for x in errors),
            'max_normal_equation_relative_error':max(x['direct_normalized'] for x in errors),
            'minimum_raw_float_eigenvalue':min(margins),'tolerance_relative':2e-7,
            'note':'Floating eigenvalues are tolerance checks; rational enumeration below is exact.'}


def counterexamples():
    x=matrix([[1],[1]])
    w=matrix([[1,0],[-2,F(5,2)]])
    kn=matrix([[F(1,100),0],[0,0]])
    star=w@x@x.T@inverse(gram(x)+kn)
    assert np.array_equal(star,matrix([[0,1],[0,F(1,2)]]))
    teacher=w@x
    def quantize(y):
        a,b=y[:,0]
        assert 0<=b<=a
        return [(1-b/a,matrix([[a],[0]])),(b/a,matrix([[a],[a]]))]
    moments={}
    noise_cov={}
    for name,v in [('base',w),('joint',star)]:
        c=zero(2,2); mean=zero(2,1); noise=zero(2,2)
        for sign in [-1,1]:
            y=v@(x+matrix([[F(sign,10)],[0]]))
            for p,z in quantize(y):
                c+=p*F(1,2)*gram(teacher-z)
                mean+=p*F(1,2)*z
                noise+=p*F(1,2)*gram(z-y)
        assert np.array_equal(mean,teacher)
        moments[name]=c
        noise_cov[name]=noise
    gap=moments['base']-moments['joint']
    assert sum(gap.diagonal())==F(-1,100)
    assert determinant(gap)==F(-3,5000)
    assert not psd(gap)
    dynamic={'kind':'outside-assumption counterexample, unbiased stochastic per-token absmax',
             'X1':dump_matrix(x),'W1':dump_matrix(w),'W2':dump_matrix(eye(2)),
             'alpha':['1','0'],'weight_noise':'zero',
             'N1':'(+/-1/10,0)^T with probabilities 1/2; independent fresh sign',
             'N2':'For 0<=b<=a, Q(a,b)=(a,a) with probability b/a, else (a,0). Noise=Q(y)-y.',
             'N3':'zero','V1_star':dump_matrix(star),'base_C':dump_matrix(moments['base']),
             'joint_C':dump_matrix(moments['joint']),'expected_activation_noise_cov':{s:dump_matrix(k) for s,k in noise_cov.items()},
             'base_MSE':str(sum(moments['base'].diagonal())),
             'joint_MSE':str(sum(moments['joint'].diagonal())),
             'gap_determinant':str(determinant(gap)),'gap_trace':str(sum(gap.diagonal())),
             'crosscheck':'Both schemes are exactly unbiased. Shared deterministic activation covariance is the failed assumption.'}
    singular={'kind':'undefined ordinary inverse, not a counterexample to repaired theorem',
              'Zbar':[['1'],['0']],'K':[['0','0'],['0','0']],
              'S':[['1','0'],['0','0']],'rank':1,'required_fix':'assume S positive definite or use Moore-Penrose inverse'}
    ridge={'kind':'counterexample to identifying the two target formulas',
           'W':'1','X':'1','Zbar':'1','lambda':'1',
           'historical_ridge_correction_target':'1','joint_target':'1/2'}
    for name,obj in [('dynamic_absmax_exact.json',dynamic),('singular_inverse.json',singular),('ridge_not_joint.json',ridge)]:
        (HERE/name).write_text(json.dumps(obj,indent=2)+'\n')
    return [dynamic,singular,ridge]


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path,default=HERE/'results.json')
    args=parser.parse_args()
    start=time.time()
    counter=counterexamples()
    floats=float_identities()
    cases=[]
    shapes=[([1,1,1],1),([2,1,2],1),([2,3,1],2),([3,2,2],1),([2,2,2,2],3)]
    for ci,(widths,n) in enumerate(shapes):
        for mi,mode in enumerate(['zero','singular','near_zero','dense_rank_one']):
            schedules=[[a]*(len(widths)-1) for a in [F(0),F(1,4),F(1,2),F(3,4),F(1)]]
            schedules.append([F(l, max(1,len(widths)-2)) for l in range(len(widths)-1)])
            for si,schedule in enumerate(schedules):
                cases.append(exact_case(widths,n,mode,schedule,100+ci*10+mi,(si%2==1)))
        print('exact shape completed',widths,'samples',n,flush=True)
    scalar=[]
    for z,k in [(F(1,2),F(1,10)),(F(9,10),F(1,100))]:
        scalar.append({'z':str(z),'k':str(k),'base':str((1-z)**2+k),
                       'noise_blind':str(k/z**2),'joint':str(k/(z**2+k))})
    out={'label':'numerical check (rational exact enumeration plus floating checks), not a general proof',
         'environment':{'python':platform.python_version(),'numpy':np.__version__},
         'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         'floating':floats,'exact_case_count':len(cases),'exact_cases':cases,
         'singular_S_encounters':sum(c['singular_S_encounters'] for c in cases),
         'counterexamples':counter,'scalar':scalar,'seconds':time.time()-start,'status':'PASS'}
    args.output.write_text(json.dumps(out,indent=2)+'\n')
    print('PASS:',len(cases),'exact rational network cases; all-layer PSD, unbiasedness and exact recursions.')
    print('PASS: 600 shape checks; scalar anchors; exact dynamic-absmax counterexample.')


if __name__=='__main__':
    main()
