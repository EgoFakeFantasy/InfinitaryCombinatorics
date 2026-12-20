import InfinitaryCombinatorics.InnerModel.ReadAD

/-! # Selected tails and hits in the graph universe -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
open YesMetaZFC.SetTheory.Combinatorics Invariants
open YesMetaZFC.SetTheory.Ideal TBE TBE.PsiSpace TBE.PsiSpace.Stars

variable {A : Set (Set ℕ)} {D K N : V.{0}.Domain} (a : Presents A K)
  (pow : V.IsPowerSetOf D naturals) (sp : V.IsFunctionSpace (pairs zf) N naturals naturals)
  (f : A → ℕ → ℕ) (p : ℕ → A) (g : ℕ → ℕ)

abbrev cuts := a.mapCode (baire sp) f

theorem tail_iff (i : A) (n : ℕ) (x : V.{0}.Domain) :
    InTail (pairs zf) (adCode a pow) (cuts a sp f) (a.code i) (natPresentation.code n) x ↔
      ∃ m ∈ row f n i, x = natPresentation.code m := by
  constructor
  · rintro ⟨X, h, b, ix, ih, nb, m, late⟩
    obtain rfl := a.value (natPresentation.subsets pow) ix
    obtain rfl := a.value (baire sp) ih
    obtain rfl := natPresentation.value natPresentation nb
    obtain ⟨k, ki, rfl⟩ := (natPresentation.inSet i.val _).mp m
    exact ⟨k, ⟨ki, le_of_not_gt fun lt => late (nat_lt.mpr lt)⟩, rfl⟩
  rintro ⟨m, ⟨mi, ge⟩, rfl⟩
  exact ⟨_, _, _, a.mapEntry (natPresentation.subsets pow) Subtype.val i,
    a.mapEntry (baire sp) f i, natPresentation.mapEntry natPresentation (f i) n,
    (natPresentation.belongs _ _).mpr mi, fun e => ge.not_gt (nat_lt.mp e)⟩

theorem caught_iff (i : A) (n : ℕ) :
    Caught (pairs zf) naturals (adCode a pow) (cuts a sp f) naturals
      (natPresentation.mapCode a p) (realCode g) (a.code i) (natPresentation.code n) ↔
      ListHit f p g i n := by
  constructor
  · rintro ⟨v, x, nv, tail, hit⟩
    obtain rfl := natPresentation.value natPresentation nv
    obtain ⟨m, mi, rfl⟩ := (tail_iff a pow sp f i n x).mp tail
    refine ⟨m, mi, ?_⟩
    rcases hit with mv | ⟨_, l, lv, j, lj, other⟩
    · exact Or.inl (nat_lt.mp mv)
    obtain ⟨k, rfl, rfl⟩ := (natPresentation.readEntry a).mp lj
    obtain ⟨r, rk, e⟩ := (tail_iff a pow sp f (p k) n _).mp other
    exact Or.inr ⟨k, nat_lt.mp lv, (natPresentation.inj e).symm ▸ rk⟩
  rintro ⟨m, mi, hit⟩
  refine ⟨_, _, natPresentation.mapEntry natPresentation g n,
    (tail_iff a pow sp f i n _).mpr ⟨m, mi, rfl⟩, ?_⟩
  rcases hit with lt | ⟨k, kg, mk⟩
  · exact Or.inl (nat_lt.mpr lt)
  exact Or.inr ⟨KP.mem_irrefl_d (ZF.modelsKP zf) _, _, nat_lt.mpr kg, _,
    natPresentation.mapEntry a p k, (tail_iff a pow sp f (p k) n _).mpr ⟨m, mk, rfl⟩⟩

def Mode (t : V.{0}.Domain) : Test → Prop
  | .menger => V.mem t naturals
  | .hurewicz => ¬ V.mem t naturals

variable {t : V.{0}.Domain} {d : Test}

theorem successful_iff (mode : Mode t d) :
    Successful (pairs zf) naturals (adCode a pow) (cuts a sp f) naturals t
      (natPresentation.mapCode a p) (realCode g) ↔ ∀ i, Hit d (ListHit f p g i) := by
  constructor
  · intro ok i
    have h := ok _ _ (a.mapEntry (baire sp) f i)
    cases d with
    | menger =>
      obtain ⟨x, m, hit⟩ := h.1 mode
      obtain ⟨n, rfl⟩ := (natPresentation.mem _).mp m
      exact ⟨n, (caught_iff a pow sp f p g i n).mp hit⟩
    | hurewicz =>
      obtain ⟨x, m, hit⟩ := h.2 mode
      obtain ⟨k, rfl⟩ := (natPresentation.mem _).mp m
      exact ⟨k, fun n kn => (caught_iff a pow sp f p g i n).mp
        (hit _ (natPresentation.point n) (fun e => kn.not_gt (nat_lt.mp e)))⟩
  intro ok x h e
  obtain ⟨i, rfl, rfl⟩ := (a.readEntry (baire sp)).mp e
  cases d with
  | menger =>
    obtain ⟨n, hit⟩ := ok i
    exact ⟨fun _ => ⟨_, natPresentation.point n, (caught_iff a pow sp f p g i n).mpr hit⟩,
      fun tm => (tm mode).elim⟩
  | hurewicz =>
    obtain ⟨k, hit⟩ := ok i
    refine ⟨fun tm => (mode tm).elim, fun _ => ⟨_, natPresentation.point k, ?_⟩⟩
    intro y m late
    obtain ⟨n, rfl⟩ := (natPresentation.mem _).mp m
    exact (caught_iff a pow sp f p g i n).mpr (hit n (le_of_not_gt fun lt => late (nat_lt.mpr lt)))

end InfinitaryCombinatorics.DoddJensen
