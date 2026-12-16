import InfinitaryCombinatorics.PCF.SpectralColumnExcess
import InfinitaryCombinatorics.PCF.SpectralRankReaders

/-!
# Expansion tests with local excess rather than a global bound

One family is chosen on all the rows. Only the tests satisfying the
excess bound need occur among the separated ranks.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X D : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : D → Cardinal.{u}} {δ θ : Cardinal.{u}} {G : X → Set I} {T : D → Set I}

/-- Run all the indicated tests. This places no cardinal bound on the
family of rows being tested, or on the number of tests. -/
theorem SeparatedRanks.tests (sep : SeparatedRanks d)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hi : #I < δ) (hp : ∀ i, δ < a i)
    (inj : Function.Injective d) (hb : ∀ y, Possible a (d y))
    (ht : ∀ y, Generates a (d y) (T y)) (hg : ∀ x, Generates a (b x) (G x))
    (cost : ∀ y, (belowIdeal a (Order.succ (d y))).Small (· ∈ (spectralExcess a b G (T y)))) :
    ∃ B, (∀ x, Generates a (b x) (B x)) ∧
      ∀ y, ∃ S, Generates a (d y) S ∧
        (belowIdeal a (Order.succ (d y))).Small (· ∈ (spectralExpansion a b B S)) := by
  classical
  have prog i := hi.trans (hp i)
  let J x := (belowIdeal a (b x)).localize (· ∈ (G x))
  choose R eq congr using fun x => spectral_selector a (J x)
  obtain ⟨e,read⟩ := sep.read hr hd hi hp inj hb ht
  choose F bound using fun y z => spectralColumn.bound hr b G (T y) (fun x => R x (e y z))
  obtain ⟨g,diag⟩ := sep.diagonal hr prog inj hb F
  obtain ⟨c,high,code⟩ := read g
  let B (x) := {i ∈ G x | g i < R x c i}
  refine ⟨B,?_,fun y => ?_⟩
  · intro x
    refine (hg x).replace (T := B x) ?_
      ((belowIdeal a _).subset_small (hg x).small (fun i (h : i ∈ B x) => h.1))
    apply (belowIdeal a _).subset_small (eq x c)
    intro i h
    exact ⟨fun he => h.2 ⟨h.1,(high i).trans_eq he.symm⟩,h.1⟩
  obtain ⟨z,hz⟩ := code y
  obtain ⟨S,sub,gen,same⟩ := (ht y).agreement_subtest hr prog hz
  refine ⟨S,gen,(below_iff_onSupport hr).mpr ?_⟩
  rintro θ ⟨U,hu,hn,htc⟩
  by_contra! bad
  have hlow := positive_threshold a hu htc bad
  apply hn
  apply U.subset_small (U.union_small (U.union_small
    (hlow _ (ht y).small) (hlow _ (cost y))) (diag y z U hu θ htc (Order.succ_le_iff.mp bad)))
  rintro i ⟨x,hx,ig,lt⟩
  refine or_iff_not_imp_left.mpr fun h => ?_
  have bd := bound y z i (fun hi => h (Or.inl hi)) (fun hi => h (Or.inr hi))
    x ⟨hx.mono sub,ig⟩
  rw [congr x _ _ (same _ hx _ (hg x))] at bd
  exact (lt.trans bd).not_ge ∘ le_of_lt

end InfinitaryCombinatorics.PCF
