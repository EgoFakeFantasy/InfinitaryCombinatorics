import InfinitaryCombinatorics.PCF.SplitCutReadings

/-!
# Split transport on the real endpoint profiles
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}
  {L : Ideal X} {p : Point τ → Section b} {ρ : Cardinal.{u}}

/-- The new family of scales here is only a comparison of the two
actual cofinality products. The cut witnesses themselves have not
been replaced. -/
theorem SplitCutReadings.order (h : SplitCutReadings J D s f p α z g χ ν)
    (w : SplitLaw J D E π) :
    ∃ Φ, SplitOrder J (J.fubini D) (endpointCofs (sectionOrd z)) (endpointCofs g) Φ := by
  let M := {i ∈ E | PersistentCut (D i) (s i) (z i) g (endpointCofs (sectionOrd z) i)}
  have v : SplitLaw J D M π := ⟨w.proper,J.eventually_and w.large h.inner,
    fun i hi => w.inner i hi.1,fun i hi => w.cells i hi.1⟩
  exact v.order (endpointCofs_regular _) (endpointCofs_regular _)
    (fun i hi => (hi.2 _ (v.inner i hi) (fun _ ha => ha)).2)

/-- Both sides read the cofinality of the given cut after any two
proper extensions. No disintegration requirement on the second law. -/
theorem SplitCutReadings.extensions (h : SplitCutReadings J D s f p α z g χ ν)
    {U : Ideal I} {V : Ideal X}
    (hu : U.IsProper) (he : J.Le U) (hv : V.IsProper) (hl : (J.fubini D).Le V) :
    HasTrueCofinality (frame (endpointCofs (sectionOrd z)) U) (length ν) ∧
    HasTrueCofinality (frame (endpointCofs g) V) (length ν) :=
  ⟨(h.outer U hu he).2,(h.ambient V hv hl).2⟩

end InfinitaryCombinatorics.PCF
