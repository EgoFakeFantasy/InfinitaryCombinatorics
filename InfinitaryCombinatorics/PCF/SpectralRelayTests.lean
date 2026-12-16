import InfinitaryCombinatorics.PCF.SpectralRelayBound

/-!
# Testing the pulled rows on the original product

Read at the threshold of each test, not on a second product.
First bound all the candidate sections label by label. Outside the
test ideal, a retained row would then have to use an old rank seen
on the single set where this diagonal bound fails.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- An old transfer table can carry a new layer at once. The old
generators themselves need not have light incidence. -/
theorem SpectralRelay.tests (h : SpectralRelay a b d C)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hi : #I < δ) (hp : ∀ i, δ < a i)
    (hb : ∀ x, Possible a (b x)) (inj : Function.Injective b)
    (sep : SeparatedRanks b) (light : LightIncidence b C)
    (gen : ∀ x, Generates a (b x) (G x)) (tr : SpectralTransfer a b G)
    (ok : ∀ y, Possible a (d y))
    {k : Z → Cardinal.{u}} (sp : SeparatedRanks k)
    (ik : Function.Injective k) (hk : ∀ z, Possible a (k z))
    (hit : ∀ ν, Possible a ν → ν ∈ range k) :
    ∃ A : Y → Set I, (∀ y, Generates a (d y) (A y)) ∧ SpectralTransfer a d A := by
  classical
  have prog (i) := hi.trans (hp i)
  choose T ht using fun z => progressive_generator hr prog (hk z)
  choose V hv using fun y => progressive_generator hr prog (ok y)
  let J (y) := (belowIdeal a (d y)).localize (· ∈ (V y))
  choose R eq congr using fun y => spectral_selector a (J y)
  obtain ⟨e,read⟩ := sp.read hr hd hi hp ik hk ht
  choose F bound using fun z p => light.relay_bound hr prog hb inj sep
    (fun y => R y (e z p))
  obtain ⟨g,diag⟩ := sp.diagonal hr prog ik hk F
  obtain ⟨c,high,code⟩ := read g
  let B (y) := relayRow a b G (C y) (V y) g (R y c)
  have hB (y) : Generates a (d y) (B y) :=
    h.generates hr prog gen (hv y) ((J y).eventually_mono (eq y c)
      fun i p => (high i).trans_eq p.symm)
  refine ⟨B,hB,SpectralExpansionBound.transfer ?_ hr prog ok⟩
  intro ν live
  obtain ⟨z,rfl⟩ := hit _ live
  obtain ⟨p,agree⟩ := code z
  obtain ⟨S,_,gs,same⟩ := (ht z).agreement_subtest hr prog agree
  have cost : (belowIdeal a (Order.succ (k z))).Small (· ∈ {i | g i < F z p i}) := by
    apply (below_iff_onSupport hr).mpr
    rintro θ ⟨U,hu,pos,hc⟩
    by_contra! bad
    exact pos (U.subset_small (diag z p U hu θ hc (Order.succ_le_iff.mp bad))
      fun _ t l => not_lt_of_gt t l)
  refine ⟨S,gs,(belowIdeal a _).subset_small (tr.expansion_small hr prog cost) ?_⟩
  rintro i ⟨y,hy,_,x,hx,ac,ig⟩
  refine ⟨x,?_,ig⟩
  have e' := congr y _ _ (same _ hy _ (hv y))
  rw [← e'] at ac
  exact ac.relay_mono (bound z p y x hx)

end InfinitaryCombinatorics.PCF
