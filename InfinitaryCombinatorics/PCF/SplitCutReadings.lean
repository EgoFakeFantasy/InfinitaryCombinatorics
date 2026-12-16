import InfinitaryCombinatorics.PCF.SplitLengthLimit

/-!
# A single physical profile at all three prescribed scales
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

/-- True readings on the outer, inner and flattened laws. In particular,
the extension in `ambient` need not be a sum of inner extensions. -/
structure SplitCutReadings (J : Ideal I) (D : I → Ideal X)
    {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {τ : Cardinal.{u}}
    (s : ∀ i, Point (a i) → Section b) (f : Point τ → Section a)
    (p : Point τ → Section b) (α : Point τ) (z : Section a)
    (g : X → Ordinal.{u}) (χ ν : Cardinal.{u}) : Prop where
  cut : Order.cof (Iio α) = ν
  flatLimit : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof
  limit : ∀ ρ < χ, J.Eventually fun i => ρ < (sectionOrd z i).cof
  flatActual : (J.fubini D).Eventually fun x =>
    endpointCofs g x = (g x).cof ∧ (g x).cof < b x
  actual : J.Eventually fun i =>
    endpointCofs (sectionOrd z) i = (sectionOrd z i).cof ∧ (sectionOrd z i).cof < a i
  ambient : PersistentCut (J.fubini D) p α g ν
  outer : PersistentCut J f α (sectionOrd z) ν
  inner : J.Eventually fun i => PersistentCut (D i) (s i) (z i) g (endpointCofs (sectionOrd z) i)

theorem SplitScales.profiled (w : SplitScales J D E π s) (hs : RowScale J f)
    (hp : RowScale (J.fubini D) p) (hc : ℵ₀ < χ)
    (hv : ν.IsRegular) (hz : Order.cof (Iio α) = ν)
    (hf : ScaleCut (J.fubini D) p α g) (ho : ScaleCut J f α (sectionOrd z))
    (hi : J.Eventually fun i => ScaleCut (D i) (s i) (z i) g)
    (hg : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof) :
    SplitCutReadings J D s f p α z g χ ν := by
  have hw := w.cof_limit hi hg
  have hu := (J.fubini D).eventually_mono (hg _ hc) fun _ h => h.le
  have ht := J.eventually_mono (hw _ hc) fun _ h => h.le
  obtain ⟨q,_,_,_⟩ := ho.subsequence hs hv hz
  obtain ⟨y⟩ := point_nonempty hv
  letI : Nonempty (Iio α) := ⟨q y⟩
  refine ⟨hz,hg,hw,?_,?_,hf.persistent hp hv hz hu,ho.persistent hs hv hz ht,?_⟩
  · exact (J.fubini D).eventually_mono ((J.fubini D).eventually_and hu (hf.bound hp))
      fun _ h => ⟨endpointCofs_actual h.1,h.2⟩
  · exact J.eventually_mono (J.eventually_and ht (ho.bound hs))
      fun _ h => ⟨endpointCofs_actual h.1,h.2⟩
  have hu' : J.Eventually fun i => (D i).Eventually fun x => ℵ₀ ≤ (g x).cof := hu
  refine J.eventually_mono (J.eventually_and w.large
    (J.eventually_and hi (J.eventually_and ht hu'))) ?_
  intro i h
  exact h.2.1.persistent (w.rows i h.1) (endpointCofs_regular _ _)
    ((sectionOrd_cof z i).symm.trans (endpointCofs_actual h.2.2.1).symm) h.2.2.2

end InfinitaryCombinatorics.PCF
