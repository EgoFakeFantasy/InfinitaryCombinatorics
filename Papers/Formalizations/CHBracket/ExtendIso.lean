import Formalizations.CHBracket.ThreadChange

/-!
# Extending a coherent family of isomorphisms at a single cut

At a limit, projection of each thread cone recovers its prescribed
coordinate. This determines how the transported isomorphism acts
on every earlier complete subalgebra.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace CS
variable {D : Λ → Type} {s t u : WithTop Λ} {M N : System.{0} (WithTop Λ)}

def Continues (e : ∀ i : Iio t, M.BA i.val ≃o N.BA i.val)
    (f : M.BA t ≃o N.BA t) : Prop :=
  ∀ i : Iio t, ∀ v : M.BA i.val, f (M.incl (mem_Iio.mp i.property).le v) =
    N.incl (mem_Iio.mp i.property).le (e i v)

variable [OrderBot Λ] (a : Iterates M D) (b : Iterates N D)
  {e : ∀ i : Iio t, M.BA i.val ≃o N.BA i.val}
  (h : Respects e)

include a b h

theorem atLimit (l : Plan.LimitCut t) : ∃ f, Continues e f := by
  obtain ⟨m,hm⟩ := a.limit l
  obtain ⟨n,hn⟩ := b.limit l
  refine ⟨m.symm.trans ((onCompletion h.threadsIso).trans n),fun i v => ?_⟩
  rw [OrderIso.trans_apply,OrderIso.trans_apply]
  apply n.symm.injective
  rw [OrderIso.symm_apply_apply]
  apply (onCompletion h.threadsIso).symm.injective
  rw [OrderIso.symm_apply_apply]
  apply completion_ext
  intro w
  rw [m.le_symm_apply,← project_le,hm,OrderIso.le_symm_apply,iso_cone,n.le_symm_apply,
    ← project_le,hn]
  exact ((e i).le_iff_le).symm

omit a b h [OrderBot Λ] in
theorem last_bound {i : Λ} (l : NextCut i t) (j : Iio t) : j.val ≤ i := by
  obtain ⟨x,hx⟩ := j
  have lt : x < t := hx
  cases x with
  | top => exact (not_top_lt lt).elim
  | coe k => exact WithTop.coe_le_coe.mpr (l.last k lt)

theorem atNext {i : Λ} (l : NextCut i t) : ∃ f, Continues e f := by
  obtain ⟨m,hm⟩ := a.successor l
  obtain ⟨n,hn⟩ := b.successor l
  let j : Iio t := ⟨i,l.lt⟩
  let f := m.symm.trans ((nextAlong (D i) (e j)).trans n)
  have k (v : M.BA (↑i : WithTop Λ)) :
      f (M.incl l.lt.le v) = N.incl l.lt.le (e j v) := by
    rw [← hm]
    change n (nextAlong (D i) (e j) (m.symm (m _))) = _
    rw [OrderIso.symm_apply_apply,nextAlong_old,hn]
  refine ⟨f,fun r v => ?_⟩
  have u : r.val ≤ (i : WithTop Λ) := last_bound l r
  rw [← M.incl_comp u l.lt.le,k,h r j u,N.incl_comp]

omit h in
theorem atStart (e : ∀ i : Iio (⊥ : WithTop Λ), M.BA i.val ≃o N.BA i.val) :
    ∃ f, Continues e f := by
  let x := a.start.1.some
  let y := b.start.1.some
  have := a.start.2
  have := b.start.2
  let f : M.P ⊥ ≃o N.P ⊥ :=
    { toFun := fun _ => y
      invFun := fun _ => x
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_rel_iff' := fun {p q} => by rw [Subsingleton.elim p q]; exact iff_of_true le_rfl le_rfl }
  exact ⟨onCompletion f,fun i => (not_lt_bot (mem_Iio.mp i.property)).elim⟩

theorem extend : ∃ f, Continues e f := by
  rcases cases_cut t with rfl|⟨i,l⟩|l
  · exact atStart a b e
  · exact atNext a b h l
  · exact atLimit a b h l

end CS

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
