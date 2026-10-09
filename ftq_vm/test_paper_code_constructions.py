"""Primary-source code data and an independent dense circulant-product oracle."""
import random
import unittest
from scripts.vm_audits.audit_cainxu_code_blocks import (PAPER, lp_checks, bb_checks, SEED,
    check_paper_parameters, read_bb_basis_and_check, read_lp_basis)
from scripts.vm_audits.library_sources import require_library


class PaperCodeConstructions(unittest.TestCase):
    def test_primary_paper_parameters_and_existing_bases(self):
        require_library(PAPER)
        check_paper_parameters()
        hx,hz=lp_checks(SEED,91)
        self.assertEqual((len(hx),len(hz)),(1911,1911))
        self.assertEqual({len(row) for row in hx+hz},{10})
        lx,lz=read_lp_basis()
        self.assertEqual((len(lx),len(lz)),(1480,1480))
        self.assertTrue(all(0<=q<5278 for row in hx+hz+lx+lz for q in row))
        hx,hz=bb_checks(31,4,[(0,0),(6,1),(27,0)],[(0,2),(15,3),(24,0)])
        lx,lz=read_bb_basis_and_check(hx,hz)
        self.assertEqual((len(hx),len(hz),len(lx),len(lz)),(124,124,10,10))
        self.assertEqual({len(row) for row in hx+hz},{6})

    def test_lp_sparse_rows_match_dense_ring_tensor_oracle(self):
        # Build polynomial Kronecker products first, then circulant-lift every
        # block. This is intentionally different from the sparse index formula.
        rng=random.Random(5278)
        def identity(n):
            return [[0 if i==j else None for j in range(n)] for i in range(n)]
        def kron(a,b,ell):
            return [[None if x is None or y is None else (x+y)%ell
                     for x in ar for y in br] for ar in a for br in b]
        def dense_rows(poly,ell):
            return [[j*ell+u for j,e in enumerate(row) for u in range(ell)
                     if e is not None and (u-t)%ell==e]
                    for row in poly for t in range(ell)]
        for _ in range(40):
            r,c,ell=rng.randint(1,3),rng.randint(1,4),rng.randint(2,8)
            seed=[[rng.randrange(ell) for _ in range(c)] for _ in range(r)]
            adjoint=[[(-seed[i][j])%ell for i in range(r)] for j in range(c)]
            x=[a+b for a,b in zip(kron(seed,identity(c),ell),kron(identity(r),adjoint,ell))]
            z=[a+b for a,b in zip(kron(identity(c),seed,ell),kron(adjoint,identity(r),ell))]
            hx,hz=lp_checks(seed,ell)
            self.assertEqual([sorted(row) for row in hx],dense_rows(x,ell))
            self.assertEqual([sorted(row) for row in hz],dense_rows(z,ell))
            self.assertTrue(all(len(set(a)&set(b))%2==0 for a in hx for b in hz))


if __name__=='__main__':
    unittest.main()
