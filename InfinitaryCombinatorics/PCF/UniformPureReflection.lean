import InfinitaryCombinatorics.PCF.PureCoverReflection

/-!
# Realizing the whole family of low tests on a single cut law

Finite compatibility is proved with a common inner cut t
and a common inner law. All small-generator tests have the
same underlying coordinate set, not a product of separate
ultrafilter spaces.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem TrueRowsBelow.anchor (h : TrueRowsBelow k B C i j)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (hr : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun t => finStep (k t) (n+1)) C τ →
      τ ∈ range (fun t => finStep (k t) (n+1))) :
    ∃ U, CutLaw C i U ∧ RowAnchor μ B j U := by
  classical
  let K := {z : ℕ × Cardinal.{u} // z.2 < μ ∧ (j,z.1+1) ∉ B z.2}
  let P (z : K) (l : Point δ) := (l,z.val.1+1) ∈ B z.val.2
  let J := cutWindow (C ∩ Iio i) i ⟨j,h.1⟩
  have hf (s : Finset K) : (J.extendBy (finitePredicateUnion P s)).IsProper := by
    rw [Ideal.extendBy_isProper_iff_not_eventually]
    rintro ⟨z,hz,hw⟩
    let N := s.sup (fun x => x.val.1)
    obtain ⟨t,hzt,hti,W,hW,hv⟩ := h.2 N z hz
    have hc : W.Eventually (finitePredicateUnion P s) := by
      apply W.eventually_mono (W.eventually_and hW.sites (hW.finalSeg z hzt))
      rintro l ⟨⟨hl,hlt⟩,hzl⟩
      exact not_not.mp (hw l ⟨hl,lt_trans hlt hti⟩ hzl)
    obtain ⟨x,hx,hc'⟩ := hW.ultra.exists_eventually_of_finset_cover (P := P) s hc
    obtain ⟨ν,hν,hj⟩ := hv x.val.1 (Finset.le_sup (f := fun z : K => z.val.1) hx)
    exact x.property.2 (row_cover_reflect hk hp hB (hr x.val.1) hW hν hj x.property.1 hc')
  obtain ⟨W,hw,hle,hsm⟩ := exists_ultrafilterDual_ideal_extending_family J P hf
  refine ⟨W,(cutWindow.law hw hle (C := C) (fun _ ht => ht)).1,?_⟩
  intro n γ hγ he
  by_contra hn
  exact (hw.small_iff_not_eventually _).mp (hsm ⟨(n,γ),hγ,hn⟩) he

end InfinitaryCombinatorics.PCF
