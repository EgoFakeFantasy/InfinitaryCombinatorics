import InfinitaryCombinatorics.PCF.PacketGraphWindow
import InfinitaryCombinatorics.PCF.Profile

/-!
# The actual cofinality of heights over the given ultrafilter

Convert the indexed scale on the constant ℵ₀ product to natural
heights without changing the site type or the reduced order.
The escape condition supplies the strict uncountability statement.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
open scoped Ordinal
universe u
variable {I : Type u} {U : Ideal I} {θ : Cardinal.{u}}

/-- Height comparison is modulo U, including for strict inequalities. -/
structure HeightChain (U : Ideal I) (θ : Cardinal.{u}) (f : Point θ → I → ℕ) : Prop where
  strict : ∀ ⦃x y⦄, x < y → U.Eventually fun i => f x i < f y i
  reaches : ∀ g : I → ℕ, ∃ x, U.Eventually fun i => g i < f x i

/-- This parameter is the cofinality of the reduced order, not the
cofinality of the unrestricted pointwise order. -/
structure HeightCofinality (U : Ideal I) (θ : Cardinal.{u}) : Prop where
  regular : θ.IsRegular
  tcf : HasTrueCofinality (frame (fun _ : I => ℵ₀) U) (length θ)

theorem heightCofinality_exists (hu : U.IsUltrafilterDual) :
    ∃ θ, HeightCofinality U θ := by
  obtain ⟨θ,hθ,ht⟩ := ultra_tcf_indexed (fun _ : I => isRegular_aleph0) hu
  exact ⟨θ,hθ,ht⟩

theorem HeightCofinality.chain (ht : HeightCofinality U θ) (hu : U.IsUltrafilterDual) :
    ∃ f, HeightChain U θ f := by
  have eq : typeLT (ULift.{u} ℕ) = typeLT (Point (ℵ₀ : Cardinal.{u})) := by
    rw [Ordinal.type_lt_ulift,Ordinal.type_nat_lt,Ordinal.type_toType,
      Cardinal.ord_aleph0,Ordinal.lift_omega0]
  obtain ⟨e⟩ := Ordinal.type_eq.mp eq
  obtain ⟨s⟩ := ht.tcf.hasScaleWitness
  let f (x : Point θ) (i : I) := (e.symm (s.seq x i)).down
  refine ⟨f,fun x y h => ?_,fun g => ?_⟩
  · have hlt := ultra_strict hu (s.not_eventuallyLe_of_lt h)
    exact U.eventually_mono hlt fun i hi => e.symm.map_rel_iff.mpr
      (lt_of_not_ge hi.2)
  · obtain ⟨x,hx⟩ := s.cofinal (fun i => e (ULift.up (g i + 1)))
    refine ⟨x,U.eventually_mono hx fun i hi => ?_⟩
    by_contra! hn
    let y : Point (ℵ₀ : Cardinal.{u}) := s.seq x i
    have hle : e (ULift.up (g i + 1)) ≤ y := hi
    have hlt : e.symm y < ULift.up (g i + 1) := Nat.lt_succ_of_le hn
    have hz : y < e (ULift.up (g i + 1)) := by
      apply e.symm.map_rel_iff.mp
      rw [e.symm_apply_apply]
      exact hlt
    exact hz.not_ge hle

theorem HeightCofinality.uncountable (ht : HeightCofinality U θ) (hu : U.IsUltrafilterDual)
    (hd : HasHeightEscape U) : ℵ₀ < θ := by
  by_contra! he
  obtain ⟨f,hf⟩ := ht.chain hu
  obtain ⟨G,hG⟩ := hd.bound ((mk_ord_toType _).trans_le he) f
  obtain ⟨x,hx⟩ := hf.reaches G
  exact hu.1.not_eventually_false (U.eventually_mono (U.eventually_and hx (hG x))
    fun _ hi => hi.1.not_ge hi.2)

theorem HeightCofinality.bound {Y : Type u} (ht : HeightCofinality U θ)
    (hu : U.IsUltrafilterDual) (hy : #Y < θ) (F : Y → I → ℕ) :
    ∃ G : I → ℕ, ∀ y, U.Eventually fun i => F y i < G i := by
  obtain ⟨f,hf⟩ := ht.chain hu
  choose x hx using fun y => hf.reaches (F y)
  obtain ⟨t,h⟩ := strict_bound ht.regular hy x
  exact ⟨f t,fun y => U.eventually_mono (U.eventually_and (hx y) (hf.strict (h y)))
    fun _ p => p.1.trans p.2⟩

end InfinitaryCombinatorics.PCF
