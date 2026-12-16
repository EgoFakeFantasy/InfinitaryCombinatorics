import InfinitaryCombinatorics.PCF.NormalizedAssembly

/-!
# Genuine signed address tests agree through ownerwise truncation
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}

theorem LowCutAssembly.cap_above (z : LowCutAssembly k S i R e x v H q)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (M : Point δ → ℕ) :
    (K.fubini (innerCutLaw x)).Eventually fun l => M (q l) < H (q l) l := by
  have ht : K.Eventually (range e) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply K.eventually_mono ht
  intro j hj
  apply (innerCutLaw x j).eventually_mono ((innerCutLaw x j).eventually_and (z.cells j hj)
    ((z.layers j hj).sweep.1 (M j)))
  intro l hl
  rw [hl.1.1]
  exact hl.2

theorem LowCutAssembly.clip_test (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (h : Point δ → ℕ) (ξ : Cardinal.{u}) :
    (K.fubini (innerCutLaw x)).Eventually fun l =>
      ((q l,aboveSlot R (h l) (q l)) ∈ G ξ ↔
       (q l,aboveSlot R (min (h l) (H (q l) l+1)) (q l)) ∈ G ξ) := by
  choose M hM using hr.system.block_agreement hr.aleph hr.size hr.vertical ξ
  apply (K.fubini (innerCutLaw x)).eventually_mono (z.cap_above he M)
  intro l hl
  rcases le_or_gt (h l) (H (q l) l + 1) with hm|hm
  · rw [min_eq_left hm]
  rw [min_eq_right hm.le]
  cases heq : h l with
  | zero => omega
  | succ r =>
    exact (hM (q l) (q l) rfl (R + r) (by omega)).trans
      (hM (q l) (q l) rfl (R + H (q l) l) (by omega)).symm

end InfinitaryCombinatorics.PCF
