import InfinitaryCombinatorics.PCF.ReaderSpectrum

/-!
# Universal strict lowering of a whole two-axis true-cofinality problem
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

theorem LowCutAssembly.universal_reader (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) :
    ∃ d : Point δ → Cardinal.{u}, (∀ l, (d l).IsRegular ∧ d l < k l) ∧
    ∀ P : Ideal (Point δ × ℕ), P.IsProper →
      ((Ideal.finiteSet ℕ).pushforward e).Le (P.pushforward Prod.fst) →
      ∃ U : Ideal (Point δ), U.IsProper ∧
        ((P.pushforward Prod.fst).fubini (innerCutLaw x)).Le U ∧
        U.pushforward (fun l => (q l,ownerColour x H q l)) = P ∧
        U.Eventually ((S ∩ Iio i) \ range e : Set (Point δ)) ∧
        (∀ l < i, U.Eventually fun j => l < j) ∧
        (∀ m : Point δ → ℕ, U.Eventually fun l => k (x (q l) (m (q l))) < d l) ∧
        (∀ τ : Cardinal.{u}, HasTrueCofinality (frame (widthAssigned k R) P) (length τ) ↔
          HasTrueCofinality (frame d U) (length τ)) := by
  let a := ownerColour x H q
  refine ⟨widthProfile v H q a,fun l => (z.layers _ (z.addr l)).bound (a l) l,?_⟩
  intro V hv he
  obtain ⟨hu,hle,hq⟩ := z.colour_lift hv he
  obtain ⟨ha,hf⟩ := z.support he
  refine ⟨V.fubini (ownerSlice x),hu,hle,hq,hle _ ha,
    fun l hl => hle _ (hf l hl),?_,fun _ => z.paired_tcf hr hv he hu hle hq⟩
  intro m
  exact hle _ (((V.pushforward Prod.fst).fubini (innerCutLaw x)).eventually_mono
    (z.owner_floor hr.strict he m) fun l h' => h' (a l) (min_le_right _ _))

end InfinitaryCombinatorics.PCF
