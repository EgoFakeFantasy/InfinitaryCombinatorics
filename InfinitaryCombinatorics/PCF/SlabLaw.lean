import InfinitaryCombinatorics.PCF.HeightSlab

/-!
# The least active label above any specified cutoff

Activity means that the entire slab sees a generator on a
positive set. It can be tested by an actual graph. In particular,
if there is no tail scale, every lower screen in the argument
is itself a true cofinality, not merely an upper estimate.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {τ ν : Cardinal.{u}} {d g : I → ℕ}

structure SlabBasis (a : A → Cardinal.{u}) (r : I → ℕ → A)
    (K : Ideal I) (B : Cardinal.{u} → Set A) (τ : Cardinal.{u}) : Prop where
  proper : K.IsProper
  regular : ∀ x, (a x).IsRegular
  prog : ∀ x, #A < a x
  generates : JechSystem a B
  traps : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → HeightTrap a r V B τ

structure SlabMinimum (K : Ideal I) (r : I → ℕ → A) (B : Cardinal.{u} → Set A)
    (d : I → ℕ) (ν : Cardinal.{u}) : Prop where
  active : ¬ (heightSlab K r d).Small (B ν)
  least : ∀ ρ < ν, (heightSlab K r d).Small (B ρ)

theorem SlabBasis.low (h : SlabBasis a r K B τ) (hν : ν < τ) :
    ∃ d, (heightSlab K r d).Small (B ν) :=
  heightSlab.profile fun V hv hl => (h.traps V hv hl).avoid ν hν

theorem SlabBasis.minimum (h : SlabBasis a r K B τ)
    (hn : ¬ ∃ g, HasTrueCofinality (frame a (heightSlab K r g)) (length τ))
    (d : I → ℕ) :
    ∃ ν < τ, SlabMinimum K r B d ν := by
  classical
  let X := {ρ | ¬ (heightSlab K r d).Small (B ρ)}
  have he : ∃ ρ ∈ X, ρ < τ := by
    by_contra hh
    obtain ⟨g,hg⟩ := heightSlab.profile (r := r) (Z := (B τ)ᶜ) (K := K)
      (fun V hv hl => V.eventually_mono (h.traps V hv hl).enter (by
        rintro i ⟨m,hm⟩
        exact ⟨m,fun n hn' hi => hi (hm n hn')⟩))
    let K' := heightSlab K r (fun i => max (d i) (g i))
    have hd : (heightSlab K r d).Le K' :=
      heightSlab.mono (K.eventually_of_forall fun _ => le_max_left _ _)
    have hl : (heightSlab K r g).Le K' :=
      heightSlab.mono (K.eventually_of_forall fun _ => le_max_right _ _)
    apply hn
    refine ⟨_,((h.generates.generates τ).tcf_of_eventually
      h.regular h.prog (show K'.IsProper from heightSlab.proper h.proper) ?_ (hl _ hg)).2⟩
    apply h.generates.below_of_avoids h.regular h.prog
    exact fun ρ hρ => hd _ (not_not.mp fun h' => hh ⟨ρ,h',hρ⟩)
  obtain ⟨ρ,hρ,hρ'⟩ := he
  obtain ⟨ν,hν,hmin⟩ := wellFounded_lt.has_min X ⟨ρ,hρ⟩
  exact ⟨ν,(le_of_not_gt (hmin ρ hρ)).trans_lt hρ',hν,
    fun ξ hξ => not_not.mp fun h' => hmin ξ h' hξ⟩

theorem SlabMinimum.graph (h : SlabMinimum K r B d ν) (hb : SlabBasis a r K B τ) :
    ∃ (V : Ideal I) (g : I → ℕ), V.IsUltrafilterDual ∧ K.Le V ∧
      (V.Eventually fun i => d i ≤ g i) ∧
      HasTrueCofinality (frame a (heightLaw V r g)) (length ν) := by
  obtain ⟨V,g,hv,hl,hg,he⟩ := heightSlab.select h.active
  refine ⟨V,g,hv,hl,hg,((hb.generates.generates ν).tcf_of_eventually hb.regular hb.prog
    (hv.pushforward (fun i => r i (g i))).1 ?_ he).2⟩
  apply hb.generates.below_of_avoids hb.regular hb.prog
  exact fun ρ hρ => heightSlab.graph hl hg _ (h.least ρ hρ)

theorem SlabMinimum.mono {ρ : Cardinal.{u}} (h : SlabMinimum K r B d ν)
    (h' : SlabMinimum K r B g ρ) (hl : K.Eventually fun i => d i ≤ g i) : ν ≤ ρ :=
  le_of_not_gt fun hn => h'.active (heightSlab.mono hl _ (h.least ρ hn))

end InfinitaryCombinatorics.PCF
