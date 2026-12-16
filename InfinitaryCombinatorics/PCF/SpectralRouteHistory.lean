import InfinitaryCombinatorics.PCF.SpectralRouteSelection

/-!
# One simultaneous choice for the whole incidence graph

Only direct incoming degrees are counted. The transitive closure of
the chosen graph need not have small degrees.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- A light graph of support reductions on the whole spectrum pays
for its closure, without prior transfer on its lower vertices. -/
theorem SpectralRoute.control (route : SpectralRoute a b (fun y x => x ∈ C y))
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular) (hi : #I < δ)
    (hp : ∀ i, δ < a i) (hb : ∀ x, Possible a (b x))
    (all : ∀ ν, Possible a ν → ν ∈ range b) (inj : Function.Injective b)
    (sep : SeparatedRanks b) (light : LightIncidence b C) :
    ∃ R, SpectralRoute a b R ∧ RouteControl a b R := by
  classical
  have prog (i) := hi.trans (hp i)
  choose V hv using fun y => progressive_generator hr prog (hb y)
  let J (y) := (belowIdeal a (b y)).localize (· ∈ (V y))
  choose A eq congr using fun y => spectral_selector a (J y)
  obtain ⟨e,read⟩ := sep.read hr hd hi hp inj hb hv
  choose F bound using fun z p => light.relay_bound hr prog hb inj sep
    (fun y => A y (e z p))
  obtain ⟨g,diag⟩ := sep.diagonal hr prog inj hb F
  obtain ⟨c,high,code⟩ := read g
  let W (y : X) := {i | g i < A y c i}
  have vis (y) : (J y).Eventually (· ∈ (W y)) :=
    (J y).eventually_mono (eq y c) fun i p => (high i).trans_eq p.symm
  refine ⟨_,route.select hr prog hv vis,?_⟩
  intro ν live
  obtain ⟨z,rfl⟩ := all _ live
  obtain ⟨p,agree⟩ := code z
  obtain ⟨S,_,gs,same⟩ := (hv z).agreement_subtest hr prog agree
  obtain ⟨T,⟨ts,gt⟩,us⟩ := gs.unsplit_subset hr prog
  have cost : (belowIdeal a (Order.succ (b z))).Small (· ∈ {i | g i < F z p i}) := by
    apply (below_iff_onSupport hr).mpr
    rintro θ ⟨U,hu,pos,hc⟩
    by_contra! bad
    exact pos (U.subset_small (diag z p U hu θ hc (Order.succ_le_iff.mp bad))
      fun _ t l => not_lt_of_gt t l)
  refine ⟨T,_,gt,us,cost,?_⟩
  rintro y x hy ⟨hx,ac⟩
  change OnSupport a {i | g i < A y c i} (b x) at ac
  have e' := congr y _ _ (same _ (hy.mono ts) _ (hv y))
  rw [← e'] at ac
  exact ac.relay_mono (bound z p y x hx)

end InfinitaryCombinatorics.PCF
