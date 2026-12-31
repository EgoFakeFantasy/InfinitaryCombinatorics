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
    {C : X → Set X} {δ : Cardinal.{u}}

/-- 已选定生成元和一套共同读码后，取一个逐行余大的筛选，
使保留的边在每个阈值都有界。这里不需要指定路径如何终止。 -/
theorem LightIncidence.control_filter (light : LightIncidence b C)
    (hr : ∀ i, (a i).IsRegular) (prog : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x))
    (all : ∀ ν, Possible a ν → ν ∈ range b) (inj : Function.Injective b)
    (sep : SeparatedRanks b) {V : X → Set I} (hv : ∀ y, Generates a (b y) (V y))
    (e : ∀ x, Point (b x) → Section a)
    (read : ∀ g : Section a, ∃ c : Section a, (∀ i, g i < c i) ∧ ∀ x, ∃ p,
      ((belowIdeal a (b x)).localize (· ∈ V x)).Eventually fun i => e x p i = c i) :
    ∃ W : X → Set I, (∀ y, ((belowIdeal a (b y)).localize (· ∈ V y)).Eventually (· ∈ W y)) ∧
      RouteControl a b (fun y x => x ∈ C y ∧ OnSupport a (W y) (b x)) := by
  classical
  let J (y) := (belowIdeal a (b y)).localize (· ∈ (V y))
  choose A eq congr using fun y => spectral_selector a (J y)
  choose F bound using fun z p => light.relay_bound hr prog hb inj sep
    (fun y => A y (e z p))
  obtain ⟨g,diag⟩ := sep.diagonal hr prog inj hb F
  obtain ⟨c,high,code⟩ := read g
  let W (y : X) := {i | g i < A y c i}
  have vis (y) : (J y).Eventually (· ∈ (W y)) :=
    (J y).eventually_mono (eq y c) fun i p => (high i).trans_eq p.symm
  refine ⟨W, vis, ?_⟩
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
  obtain ⟨e,read⟩ := sep.read hr hd hi hp inj hb hv
  obtain ⟨W, vis, h⟩ := light.control_filter hr prog hb all inj sep hv e read
  exact ⟨_, route.select hr prog hv vis, h⟩

end InfinitaryCombinatorics.PCF
