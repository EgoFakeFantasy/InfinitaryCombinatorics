import InfinitaryCombinatorics.PCF.FullSupportProjection

/-!
# Inner laws can be replaced on a null set of sites
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem fubini_ae_congr {W' : X → Ideal I} (he : K.Eventually fun x => W x = W' x) :
    K.fubini W = K.fubini W' := by
  refine Ideal.ext fun S => ?_
  change (K.Eventually fun x => (W x).Small S) ↔ (K.Eventually fun x => (W' x).Small S)
  exact ⟨fun h => K.eventually_mono (K.eventually_and h he) fun _ hx => hx.2 ▸ hx.1,
    fun h => K.eventually_mono (K.eventually_and h he) fun _ hx => hx.2.symm ▸ hx.1⟩

def FixedHeightLaw (K : Ideal X) (m : X → ℕ) : Set (Ideal X) :=
  {P | P.IsUltrafilterDual ∧ K.Le P ∧ ∃ n, P.Eventually (fun x => m x = n)}

theorem fixedHeight_pos {m : X → ℕ} {n : ℕ} {S : X → Prop}
    (h : ¬ K.Small (fun x => S x ∧ m x = n)) :
    ∃ P ∈ FixedHeightLaw K m, P.Eventually S := by
  let T (x : X) := S x ∧ m x = n
  have hh : (K.localize T).IsProper := (Ideal.localize_isProper_iff K T).mpr h
  obtain ⟨P,hP,hp⟩ := exists_ultrafilterDual_ideal_extending _ hh
  have he : P.Eventually T := hp _ (K.subset_small K.empty_small fun _ u => u.1 u.2)
  exact ⟨P,⟨hP,Ideal.le_trans (K.le_localize T) hp,n,
    P.eventually_mono he fun _ ht => ht.2⟩,P.eventually_mono he fun _ ht => ht.1⟩

end InfinitaryCombinatorics.PCF
