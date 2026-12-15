import InfinitaryCombinatorics.PCF.SlabWidth

/-!
# A cofinal family of lower true cofinalities

Every value is witnessed by an actual graph over a legal
extension of the same Fréchet trace. Only these extensions,
not the definition of the array, may vary along the sequence.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {τ ν : Cardinal.{u}} {d g : I → ℕ}

variable {b : (I → ℕ) → Cardinal.{u}} {V : (I → ℕ) → Ideal I} {f : (I → ℕ) → I → ℕ}
  {e : ℕ → I}

theorem SlabAscent.cut
    (h : SlabAscent a r ((Ideal.finiteSet ℕ).pushforward e) B τ b V f)
    (he : Function.Injective e) :
    ∃ (θ χ : Cardinal.{u}) (_ : θ.IsRegular) (v : Point θ → I → ℕ),
      lift.{u} Invariants.boundingNumber ≤ θ ∧ θ ≤ lift.{u} Invariants.dominatingNumber ∧
      χ.ord.cof = θ ∧ χ ≤ τ ∧ StrictMono (b ∘ v) ∧ Factors (b ∘ v) χ ∧
      ∀ d, ∃ x, b d < b (v x) := by
  obtain ⟨θ,hθ,v,hs,hc⟩ := cofinal_minima b h.lower h.grows
  obtain ⟨hb,hd⟩ := ladder_width_bounds he (fun _ _ => h.monotone) hθ hs hc
  letI := point_nonempty hθ
  letI := Cardinal.noMaxOrder hθ.aleph0_le
  let χ := ⨆ x, (b ∘ v) x
  have hl (i) : (b ∘ v) i < χ := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (hs hj).trans_le (le_ciSup Cardinal.bddAbove_of_small j)
  have hu (ν) (hν : ν < χ) : ∃ i, ν < (b ∘ v) i := by
    by_contra! hn
    exact hν.not_ge (ciSup_le hn)
  have ht := (cof_ord_of_cardinal_sequence hs hl hu).trans
    ((Ordinal.cof_toType _).trans hθ.cof_ord)
  refine ⟨θ,χ,hθ,v,hb,hd,ht,ciSup_le (fun i => (h.lower (v i)).le),hs,
    ⟨fun i => h.regular (v i),hl,?_⟩,hc⟩
  intro ν hν
  obtain ⟨i,hi⟩ := hu ν hν
  exact ⟨i,fun j hj => hi.trans_le (hs.monotone hj)⟩

end InfinitaryCombinatorics.PCF
