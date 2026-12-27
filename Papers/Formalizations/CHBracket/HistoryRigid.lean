import Formalizations.CHBracket.IndexMatch

/-!
# A code determines its terminal vertex

Separation forms the set of mismatches in the model. Internal
foundation gives a first mismatch. An earlier of two mismatched
vertices would have been accepted in the other history as well.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace ErdosRado
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Mismatch_d / mismatch_m (f g x) in M using I :=
  ⟪∃ y, matched_sat_l(f,g,x,y) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

variable {I} {w c R C : M.Domain} {x y u v n : M.Domain}
  {A B : Presentation I w c R C}
variable (zf : M.Models ZF) (hc : M.IsOrdinal c) (paint : Paint_d I w c R)

include zf hc paint

theorem not_before (h : Match A B x y)
    (prev : ∀ {u v}, Match A B u v → M.mem u x → u = v) : ¬ M.mem x y := by
  intro lt
  have xb := (hc.mem B.vertex).transitive _ (B.history.1 _ h.right) x lt
  have accepted : M.mem x B.H := by
    apply (B.history.2 x xb).mpr
    intro v vx hv
    obtain ⟨u,k⟩ := Match.total hc paint A (A := B) hv
    have ux := Match.order zf hc paint k h.symm
      ((hc.mem B.vertex).mem (B.history.1 _ h.right) |>.transitive x lt v vx)
    obtain rfl := prev k.symm ux
    intro n hn e
    exact (A.history.2 x (A.history.1 x h.left)).mp h.left _ ux k.right _ hn (k.colour hn e)
  obtain ⟨u,k⟩ := Match.total hc paint A (A := B) accepted
  have ux := Match.order zf hc paint k h.symm lt
  exact KP.mem_irrefl_d (ZF.modelsKP zf) _ ((prev k.symm ux) ▸ ux)

theorem fixed (h : Match A B x y) : x = y := by
  have hExt := zf.1
  let f := A.f
  let g := B.f
  let S := A.H
  obtainₛ D, hd := ⟪u ∈ S | mismatch_sat_l(f,g,u)⟫ using I
  by_contra ne
  have bad : M.mem x D := (hd x).mpr ⟨h.left,y,h,ne⟩
  obtain ⟨u,hu,first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf) ⟨x,bad⟩
  obtain ⟨_,v,k,l⟩ := (hd u).mp hu
  have uv : Match A B u v := k
  have prev : ∀ {p q}, Match A B p q → M.mem p u → p = q := by
    intro p q m pu
    by_contra d
    exact first p ((hd p).mpr ⟨m.left,q,m,d⟩) pu
  have uc := hc.transitive _ A.vertex u (A.history.1 _ uv.left)
  have vc := hc.transitive _ B.vertex v (B.history.1 _ uv.right)
  rcases hc.compare_eq_l zf.1 uc vc with eq|a|b
  · exact l eq
  · exact not_before zf hc paint uv prev a
  exact not_before zf hc paint uv.symm
    (fun m r => (prev m.symm (Match.order zf hc paint m uv.symm r)).symm) b

theorem terminal_not_mem (A B : Presentation I w c R C) : ¬ M.mem A.b B.b := by
  intro l
  have h : M.mem A.b B.H := by
    apply (B.history.2 _ l).mpr
    intro x _ hx
    obtain ⟨y,k⟩ := Match.total hc paint A (A := B) hx
    obtain rfl := fixed zf hc paint k
    exact fun _ hn e => k.colour hn e
  obtain ⟨y,k⟩ := Match.total hc paint A (A := B) h
  have eq := fixed zf hc paint k
  exact KP.mem_irrefl_d (ZF.modelsKP zf) _ (eq.symm ▸ A.history.1 _ k.right)

theorem code_unique {a b} (ha : M.mem a c) (hb : M.mem b c)
    (x : Code_d I w R a C) (y : Code_d I w R b C) : a = b := by
  obtain ⟨H,f,h,u⟩ := x
  obtain ⟨K,g,k,v⟩ := y
  let A : Presentation I w c R C := ⟨a,H,f,ha,h,u⟩
  let B : Presentation I w c R C := ⟨b,K,g,hb,k,v⟩
  rcases hc.compare_eq_l zf.1 ha hb with e|l|l
  · exact e
  · exact (terminal_not_mem zf hc paint A B l).elim
  exact (terminal_not_mem zf hc paint B A l).elim

end ErdosRado

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
