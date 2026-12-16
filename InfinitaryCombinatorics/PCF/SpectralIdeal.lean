import InfinitaryCombinatorics.PCF.SpectralPasting
import InfinitaryCombinatorics.PCF.FourthSuccessor
import InfinitaryCombinatorics.PCF.StationaryIdeal

/-!
# The ideal of supports admitting full spectral nesting

A failure concentrates at an aleph fixed point. Every positive restriction
for the witnessing ultrafilter still has at least as many possible
cofinalities as that fixed point. This uses the fourth-successor theorem
only for an auxiliary interval, never for an arbitrary sparse spectrum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}}

/-- Supports on which a single nested family exists for every spectral label. -/
def spectralIdeal (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) : Ideal I where
  Small S := HasSpectralSystem (fun i : {j // S j} => a i.val)
  empty_small := by
    apply spectral_full (fun i => hr i.val) (fun i => (mk_subtype_le _).trans_lt (hp i.val))
    exact (finite_range _).inter_of_left _
  subset_small := by
    intro S T h ht
    let p (i : {j // T j}) : {j // S j} := ⟨i.val,ht _ i.property⟩
    exact h.comap (fun i => hr i.val) p (fun i => (mk_subtype_le T).trans_lt (hp i.val))
  union_small := by
    intro S T h k
    let W := {j // S j ∨ T j}
    let L := {i : W | S i.val}
    let R := {i : W | T i.val}
    let p (i : L) : {j // S j} := ⟨i.val.val,i.property⟩
    let q (i : R) : {j // T j} := ⟨i.val.val,i.property⟩
    have pp (i : W) : #W < a i.val := (mk_subtype_le _).trans_lt (hp i.val)
    exact HasSpectralSystem.of_cover (S := L) (T := R) (fun i : W => hr i.val) pp
      (fun i => i.property)
      (h.comap (fun i => hr i.val) p (fun i => (mk_set_le L).trans_lt (pp i.val)))
      (k.comap (fun i => hr i.val) q (fun i => (mk_set_le R).trans_lt (pp i.val)))

theorem spectralIdeal_proper_iff (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    (spectralIdeal hr hp).IsProper ↔ ¬ HasSpectralSystem a := by
  apply not_congr
  change HasSpectralSystem (fun i : {j : I // True} => a i.val) ↔ _
  exact ⟨fun h => h.comap (fun i => hr i.val) (fun i => ⟨i,trivial⟩) hp,
    fun h => h.comap hr Subtype.val (fun i => (mk_subtype_le _).trans_lt (hp i.val))⟩

theorem spectralIdeal_light (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {U : Ideal I} (he : Ideal.Le (spectralIdeal hr hp) U) (ν) :
    U.Small (· ∈ {i | a i = ν}) := by
  apply he
  let S := {i | a i = ν}
  apply spectral_full (a := fun i : S => a i.val) (fun i => hr i.val)
    (fun i => (mk_set_le S).trans_lt (hp i.val))
  refine (finite_singleton ν).subset ?_
  rintro _ ⟨⟨i,rfl⟩,_⟩
  exact i.property

theorem spectralIdeal_many (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {U : Ideal I} (hu : U.IsUltrafilterDual) (he : Ideal.Le (spectralIdeal hr hp) U)
    {μ : Cardinal.{u}} (ht : ∀ ξ < μ, U.Eventually (· ∈ {i | ξ < a i}))
    {S : Set I} (hs : ¬ U.Small (· ∈ S)) :
    lift.{u+1} μ ≤ #{ν // Possible (fun i : S => a i.val) ν} := by
  classical
  by_contra! h
  obtain ⟨ξ,hξ,hl⟩ := lt_lift_iff.mp h
  let T := {i | i ∈ S ∧ ξ < a i}
  let c (i : T) := a i.val
  let p (i : T) : S := ⟨i.val,i.property.1⟩
  have pos (ν) (hν : Possible c ν) : Possible (fun i : S => a i.val) ν :=
    possible_of_possible (fun i => hr i.val) (fun i => (mk_set_le T).trans_lt (hp i.val))
      (fun i => possible_coordinate _ (fun j : S => hr j.val) (p i)) hν
  have hb : #{ν // Possible c ν} ≤ lift.{u+1} ξ := by
    apply le_trans _ hl.ge
    exact mk_le_of_injective (f := fun x : {ν // Possible c ν} =>
      (⟨x.val,pos _ x.property⟩ : {ν // Possible (fun i : S => a i.val) ν}))
      (fun _ _ e => Subtype.ext (congrArg (Subtype.val : {ν // Possible (fun i : S => a i.val) ν} → _) e))
  have ft : (range c ∩ Iic ξ).Finite := by
    refine Set.finite_empty.subset ?_
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact (i.property.2.not_ge hi).elim
  have hh : HasSpectralSystem c :=
    spectral_set (a := c) (Λ := {ν | Possible c ν}) (fun i => hr i.val)
      (fun i => (mk_set_le T).trans_lt (hp i.val)) hb ft (fun _ h => h)
  have ht' : U.Eventually (· ∈ T) :=
    U.eventually_and ((hu.small_or_compl_small (· ∈ S)).resolve_left hs) (ht ξ hξ)
  exact hu.not_small_and_compl_small (· ∈ T) ⟨he (· ∈ T) hh,ht'⟩
end InfinitaryCombinatorics.PCF
