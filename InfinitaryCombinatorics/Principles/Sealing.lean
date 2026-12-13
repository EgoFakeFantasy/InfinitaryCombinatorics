import InfinitaryCombinatorics.Principles.Trees
import InfinitaryCombinatorics.Principles.Diamond
import Mathlib.Order.Zorn

namespace InfinitaryCombinatorics.LevelTree
open Set Cardinal
universe u
variable {X Y : Type u} [LinearOrder X] (T : LevelTree X Y)

def Comparable (p q : X × Y) : Prop :=
  p = q ∨ T.rel p.1 p.2 q.1 q.2 ∨ T.rel q.1 q.2 p.1 p.2

/-- Extend any antichain to one predense on the entire tree. -/
theorem predense_extension {A} (ha : T.Antichain A) :
    ∃ B, A ⊆ B ∧ T.Antichain B ∧
      ∀ i y, y ∈ T.level i → ∃ q ∈ B, T.Comparable (i,y) q := by
  classical
  have hub : ∀ c ⊆ {B | T.Antichain B}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ B ∈ {B | T.Antichain B}, ∀ D ∈ c, D ⊆ B := by
    intro c hc hchain _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ h => subset_sUnion_of_mem h⟩
    · rintro a ⟨B,hB,h⟩
      exact (hc hB).1 a h
    · rintro a ⟨B,hB,h⟩ b ⟨D,hD,g⟩
      by_cases he : B = D
      · subst D; exact (hc hB).2 a h b g
      rcases hchain hB hD he with hd | hd
      · exact (hc hD).2 a (hd h) b g
      · exact (hc hB).2 a h b (hd g)
  obtain ⟨B,hB,hm⟩ := zorn_subset_nonempty _ hub A ha
  refine ⟨B,hB,hm.1,?_⟩
  intro i y hy
  by_contra! hn
  have hi : T.Antichain (insert (i,y) B) := by
    constructor
    · rintro p (rfl | hp)
      · exact hy
      · exact hm.1.1 p hp
    · rintro p (rfl | hp) q (rfl | hq) hr
      · exact lt_irrefl _ (T.valid hr).1
      · exact hn q hq (Or.inr (Or.inl hr))
      · exact hn p hp (Or.inr (Or.inr hr))
      · exact hm.1.2 p hp q hq hr
  exact hn _ (hm.2 hi (subset_insert _ _) (mem_insert _ _)) (Or.inl rfl)

variable [WellFoundedLT X] [NoMaxOrder X]

/-- Club of stages closed under a function defined on earlier nodes. -/
theorem closure_club (hc : Order.cof X ≠ ℵ₀) (hi : ∀ x : X, #(Iic x) < Order.cof X)
    (hl : ∀ x, #(T.level x) < Order.cof X) (f : ∀ i, T.level i → X) :
    ∃ C, IsClub C ∧ ∀ x ∈ C, ∀ i < x, ∀ y, f i y < x := by
  choose up hup using fun i : X => exists_gt i
  let D (i : X) := ⋂ y : T.level i, Ici (up (f i y))
  have hd : ∀ i, IsClub (D i) := fun i => IsClub.iInter hc
    (by simpa using hl i) (fun _ => PcfProject.isClub_Ici _)
  have hdiag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (alpha := X) (fun x => by simpa using hi x)
  exact ⟨_, hdiag D hd, fun x hx i hix y =>
    (hup _).trans_le (mem_iInter.mp (show x ∈ D i from hx i hix) y)⟩

/-- The local obligation at a guessed level. This is imposed only when
the decoded set is a predense antichain of the truncated tree. -/
def Seals (d : X → Set X) (code : X × Y → X) (S : Set X) : Prop :=
  ∀ x ∈ S, let A := {p : X × Y | p.1 < x ∧ p.2 ∈ T.level p.1 ∧ code p ∈ d x}
           T.Antichain A →
           (∀ i < x, ∀ y ∈ T.level i, ∃ q ∈ A, T.Comparable (i,y) q) →
           ∀ z ∈ T.level x, ∃ q ∈ A, T.rel q.1 q.2 x z

/-- The global chain condition follows from local sealing. Club closure
is needed twice, for the coding map and for predensity witnesses. -/
theorem cc_of_sealing (hc : Order.cof X ≠ ℵ₀) (hi : ∀ x : X, #(Iic x) < Order.cof X)
    (hl : ∀ x, #(T.level x) < Order.cof X)
    {S : Set X} {d : X → Set X} {code : X × Y → X}
    (hinj : InjOn code {p | p.2 ∈ T.level p.1})
    (hd : ∀ U : Set X, Stationary {x | x ∈ S ∧ d x = U ∩ Iio x})
    (hs : T.Seals d code S) : T.ChainCondition := by
  classical
  intro A ha
  obtain ⟨B,hAB,hB,hpred⟩ := T.predense_extension ha
  choose q hq hcomp using fun i => fun y : T.level i => hpred i y y.property
  obtain ⟨C,hC,hcode⟩ := T.closure_club hc hi hl (fun i y => code (i,y.val))
  obtain ⟨D,hD,hq'⟩ := T.closure_club hc hi hl (fun i y => (q i y).1)
  obtain ⟨x,⟨hx,he⟩,hc',hd'⟩ := hd (code '' B) _ (hC.inter hc hD)
  let R := {p : X × Y | p.1 < x ∧ p.2 ∈ T.level p.1 ∧ code p ∈ d x}
  have sub : R ⊆ B := by
    rintro p ⟨_,hp,hm⟩
    rw [he] at hm
    obtain ⟨b,hb,hbp⟩ := hm.1
    exact hinj (hB.1 b hb) hp hbp ▸ hb
  have low (p : X × Y) (hp : p ∈ B) (hpx : p.1 < x) : p ∈ R := by
    refine ⟨hpx,hB.1 p hp,?_⟩
    rw [he]
    exact ⟨mem_image_of_mem _ hp,hcode x hc' p.1 hpx ⟨p.2,hB.1 p hp⟩⟩
  have hR : T.Antichain R := ⟨fun p hp => hB.1 p (sub hp),
    fun p hp r hr => hB.2 p (sub hp) r (sub hr)⟩
  have bar := hs x hx hR (fun i hix y hy =>
    ⟨_,low _ (hq i ⟨y,hy⟩) (hq' x hd' i hix ⟨y,hy⟩),hcomp i ⟨y,hy⟩⟩)
  have bound (p : X × Y) (hp : p ∈ B) : p.1 < x := by
    by_contra! hn
    rcases hn.eq_or_lt with rfl | hxp
    · obtain ⟨r,hr,hh⟩ := bar _ (hB.1 p hp)
      exact hB.2 r (sub hr) p hp hh
    · obtain ⟨z,hz,_⟩ := T.pred hxp (hB.1 p hp)
      obtain ⟨r,hr,hh⟩ := bar z (T.valid hz).2.1
      exact hB.2 r (sub hr) p hp (T.trans hh hz)
  have hsmall : code '' B ⊆ Iic x := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hcode x hc' _ (bound p hp) ⟨_,hB.1 p hp⟩).le
  have hbi : InjOn code B := hinj.mono fun p hp => hB.1 p hp
  have heq : #(code '' B) = #B := Cardinal.mk_image_eq_of_injOn _ _ hbi
  exact (mk_le_mk_of_subset hAB).trans_lt (heq ▸
    ((mk_le_mk_of_subset hsmall).trans_lt ((hi x).trans_le (Order.cof_le_cardinalMk X))))

/-- A splitting construction sealing the diamond guesses is Suslin. -/
theorem suslin_of_sealing (hc : Order.cof X ≠ ℵ₀) (hi : ∀ x : X, #(Iic x) < Order.cof X)
    (hr : Order.cof X = #X) (ht : T.IsTree) (hsp : T.Splits)
    {S : Set X} {d : X → Set X} {code : X × Y → X}
    (hinj : InjOn code {p | p.2 ∈ T.level p.1})
    (hd : ∀ U : Set X, Stationary {x | x ∈ S ∧ d x = U ∩ Iio x})
    (hs : T.Seals d code S) : T.Suslin :=
  T.splitting_suslin ht hsp (T.cc_of_sealing hc hi (fun x => (ht.2 x).trans_eq hr.symm)
    hinj hd hs)

end InfinitaryCombinatorics.LevelTree
