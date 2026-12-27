import Formalizations.MeetingMAD.GlobalSchedule
import InfinitaryCombinatorics.MAD.Katetov
import InfinitaryCombinatorics.MAD.ShelahTower

/-!
# Actual binary labels for a proper source ideal

The ideal on the target may be a pullback of a coded source along a
candidate Katětov map. The address argument and immutable tag-book
construction are independent of the finite packet source. The local
full-branch and prefix-escape assumptions are exposed separately.
-/

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

def GlobalPosSplit (I : SetIdeal ℕ) (X C : Set ℕ) : Prop :=
  I.Positive (X ∩ C) ∧ I.Positive (X \ C)

def GlobalBook.Signed (S : GlobalBook) (H : Set Tag) (D : Path) : Prop :=
  ∀ i, D i = S.cut H D i ∨ D i = (S.cut H D i)ᶜ

abbrev GlobalSmall (I : SetIdeal ℕ) (X : Set ℕ) : Prop := I.Small (· ∈ X)

def GlobalFiniteSmall (I : SetIdeal ℕ) : Prop :=
  ∀ X : Set ℕ, X.Finite → GlobalSmall I X

def GlobalPPlus (I : SetIdeal ℕ) : Prop :=
  ∀ Q : ℕ → Set ℕ, Antitone Q → (∀ n, I.Positive (Q n)) →
    ∃ Y, I.Positive Y ∧ ∀ n, AlmostSubset Y (Q n)

noncomputable def globalPick (I : SetIdeal ℕ) (X C : Set ℕ) : Set ℕ := by
  classical
  exact if GlobalSmall I (X \ C) then C else Cᶜ

theorem globalPick_cases (I : SetIdeal ℕ) (X C : Set ℕ) :
    globalPick I X C = C ∨ globalPick I X C = Cᶜ := by
  unfold globalPick
  split <;> simp

theorem globalPick_small {I : SetIdeal ℕ} {X C : Set ℕ}
    (h : ¬ GlobalPosSplit I X C) : GlobalSmall I (X \ globalPick I X C) := by
  unfold globalPick
  split
  · assumption
  · rename_i w
    rw [Set.sdiff_compl]
    exact not_not.mp fun e => h ⟨e,w⟩

private theorem global_pos_mono {I : SetIdeal ℕ} {X Y : Set ℕ}
    (hx : I.Positive X) (h : X ⊆ Y) : I.Positive Y :=
  fun hy => hx (I.subset_small hy h)

theorem globalPick_unique {I : SetIdeal ℕ} {X C Y : Set ℕ} (hx : I.Positive X)
    (hy : Y = C ∨ Y = Cᶜ) (s : GlobalSmall I (X \ Y)) :
    globalPick I X C = Y ∧ ¬ GlobalPosSplit I X C := by
  rcases hy with rfl | rfl
  · exact ⟨by simp [globalPick,s],fun p => p.2 s⟩
  · rw [Set.sdiff_compl] at s
    have q : ¬ GlobalSmall I (X \ C) := by
      intro w
      apply hx
      exact I.subset_small (I.union_small s w) fun x e => by
        by_cases h : x ∈ C
        · exact Or.inl ⟨e,h⟩
        · exact Or.inr ⟨e,h⟩
    exact ⟨by simp [globalPick,q],fun p => p.1 s⟩

private noncomputable def globalBack (i : GIndex) (f : ∀ j : GIndex, j < i → Set ℕ) :
    Path := by
  classical
  exact fun j => if h : j < i then f j h else ∅

noncomputable def globalAddress (S : GlobalBook) (H : Set Tag)
    (I : SetIdeal ℕ) (X : Set ℕ) : Path :=
  wellFounded_lt.fix (C := fun _ => Set ℕ)
    fun i f => globalPick I X (S.cut H (globalBack i f) i)

theorem globalAddress_at (S : GlobalBook) (H : Set Tag)
    (I : SetIdeal ℕ) (X : Set ℕ) (i : GIndex) :
    globalAddress S H I X i = globalPick I X (S.cut H (globalAddress S H I X) i) := by
  have eq : globalAddress S H I X i =
      globalPick I X (S.cut H (globalBack i (fun j _ => globalAddress S H I X j)) i) :=
    WellFounded.fix_eq _ _ _
  rw [eq]
  exact congrArg (globalPick I X) (S.same_cut (fun _ l => by simp [globalBack,l]))

theorem globalAddress_signed (S : GlobalBook) (H : Set Tag)
    (I : SetIdeal ℕ) (X : Set ℕ) : S.Signed H (globalAddress S H I X) := by
  intro i
  rw [globalAddress_at]
  exact globalPick_cases _ _ _

/-- A full detector is needed only on the canonical address which chooses
the side with small loss whenever the cut is not a true split. -/
def GlobalBook.FullSplit (S : GlobalBook) (I : SetIdeal ℕ) (H : Set Tag) : Prop :=
  ∀ X, I.Positive X →
    ∃ i, GlobalPosSplit I X (S.cut H (globalAddress S H I X) i)
variable (S : GlobalBook) (H : Set Tag) (I : SetIdeal ℕ)

noncomputable def globalStop (split : S.FullSplit I H) {X : Set ℕ}
    (hx : I.Positive X) : GIndex :=
  wellFounded_lt.min {i | GlobalPosSplit I X (S.cut H (globalAddress S H I X) i)}
    (split X hx)

theorem globalStop_positive (split : S.FullSplit I H) {X : Set ℕ}
    (hx : I.Positive X) :
    GlobalPosSplit I X (S.cut H (globalAddress S H I X) (globalStop S H I split hx)) :=
  wellFounded_lt.min_mem {i | GlobalPosSplit I X (S.cut H (globalAddress S H I X) i)}
    (split X hx)

theorem globalEarly_small (split : S.FullSplit I H) {X : Set ℕ}
    (hx : I.Positive X) {i : GIndex} (l : i < globalStop S H I split hx) :
    GlobalSmall I (X \ globalAddress S H I X i) := by
  rw [globalAddress_at]
  exact globalPick_small (fun e => l.not_ge (wellFounded_lt.min_le
    (s := {j | GlobalPosSplit I X (S.cut H (globalAddress S H I X) j)}) (x := i) e))

private theorem globalTransfer {I : SetIdeal ℕ} (fin : GlobalFiniteSmall I)
    {X Y C : Set ℕ} (sub : AlmostSubset Y X) (h : GlobalSmall I (X \ C)) :
    GlobalSmall I (Y \ C) := by
  apply I.subset_small (I.union_small (fin _ sub) h)
  intro x e
  by_cases hx : x ∈ X
  · exact Or.inr ⟨hx,e.2⟩
  · exact Or.inl ⟨e.1,hx⟩

theorem globalAddress_mono (fin : GlobalFiniteSmall I) (split : S.FullSplit I H)
    {X Y : Set ℕ} (hx : I.Positive X) (hy : I.Positive Y)
    (sub : AlmostSubset Y X) :
    Agree (globalAddress S H I Y) (globalAddress S H I X)
      (globalStop S H I split hx) ∧
      globalStop S H I split hx ≤ globalStop S H I split hy := by
  have get (i) (l : i < globalStop S H I split hx) :
      globalAddress S H I Y i = globalAddress S H I X i ∧
      ¬ GlobalPosSplit I Y (S.cut H (globalAddress S H I Y) i) := by
    have wf : WellFounded ((· < ·) : GIndex → GIndex → Prop) := wellFounded_lt
    induction i using wf.induction with
    | h i ih =>
      have e := S.same_cut (H := H) (D := globalAddress S H I Y)
        (E := globalAddress S H I X) (i := i) fun j u => (ih j u (u.trans l)).1
      have s := globalTransfer fin sub (globalEarly_small S H I split hx l)
      have old := globalAddress_signed S H I X i
      rw [globalAddress_at S H I Y i,e]
      exact globalPick_unique hy old s
  exact ⟨fun _ l => (get _ l).1,le_of_not_gt fun l =>
    (get _ l).2 (globalStop_positive S H I split hy)⟩

noncomputable def globalFork (split : S.FullSplit I H) {X : Set ℕ}
    (hx : I.Positive X) (w : Bool) :=
  X ∩ side (S.cut H (globalAddress S H I X) (globalStop S H I split hx)) w

theorem globalFork_pos (split : S.FullSplit I H) {X : Set ℕ}
    (hx : I.Positive X) (w : Bool) : I.Positive (globalFork S H I split hx w) := by
  cases w with
  | false => exact (globalStop_positive S H I split hx).2
  | true => exact (globalStop_positive S H I split hx).1

theorem globalFork_code (fin : GlobalFiniteSmall I) (split : S.FullSplit I H)
    {X Y : Set ℕ} (hx : I.Positive X) (hy : I.Positive Y) (w : Bool)
    (sub : AlmostSubset Y (globalFork S H I split hx w)) :
    globalStop S H I split hx < globalStop S H I split hy ∧
    globalAddress S H I Y (globalStop S H I split hx) =
      side (S.cut H (globalAddress S H I X) (globalStop S H I split hx)) w := by
  have eq := globalAddress_mono S H I fin split hx hy
    (sub.trans (almostSubset_of_subset inter_subset_left))
  have c := S.same_cut (H := H) eq.1
  let M := S.cut H (globalAddress S H I X) (globalStop S H I split hx)
  have u : side M w = M ∨ side M w = Mᶜ := by cases w <;> simp [side]
  have v := globalPick_unique hy u
    (fin _ (sub.trans (almostSubset_of_subset inter_subset_right)))
  refine ⟨eq.2.lt_of_ne ?_,?_⟩
  · intro e
    apply v.2
    have q := globalStop_positive S H I split hy
    rwa [← e,c] at q
  · rw [globalAddress_at,c]
    exact v.1

/-- Continuum many incompatible candidate read histories, from source P+
only. Freshness excludes old extensions, not merely old equality. -/
theorem globalFreshAddress (fin : GlobalFiniteSmall I) (pplus : GlobalPPlus I)
    (split : S.FullSplit I H) (hc : #H < 𝔠) {X : Set ℕ}
    (hx : I.Positive X) :
    ∃ Y : Set ℕ, Y ⊆ X ∧ ∃ hy : I.Positive Y,
      FreshAt H (globalAddress S H I Y) (globalStop S H I split hy) := by
  classical
  let V := {X : Set ℕ // I.Positive X}
  let go (x : V) (w : Bool) : V :=
    ⟨globalFork S H I split x.property w,globalFork_pos S H I split x.property w⟩
  let Q (f : ℕ → Bool) (n : ℕ) : V := Nat.rec (motive := fun _ => V) ⟨X,hx⟩
    (fun n a => go a (f n)) n
  let d (v : V) := globalStop S H I split v.property
  let C (v : V) := S.cut H (globalAddress S H I v.val) (d v)
  let reads (u : Tag) (f : ℕ → Bool) :=
    ∀ n, d (Q f n) < u.stop ∧ u.path (d (Q f n)) = side (C (Q f n)) (f n)
  have unique (u f g) (h : reads u f) (k : reads u g) : f = g := by
    have step (n) (he : Q f n = Q g n) : f n = g n := by
      have l := (h n).2
      rw [he] at l
      have eq := l.symm.trans (k n).2
      have eq' := Set.ext_iff.mp eq 0
      revert eq'
      cases f n <;> cases g n <;> simp [side]
    funext n
    apply step
    induction n with
    | zero => rfl
    | succ n ih =>
      change go (Q f n) (f n) = go (Q g n) (g n)
      rw [step n ih,ih]
  have free : ∃ f, ∀ u ∈ H, ¬ reads u f := by
    by_contra! hn
    choose u hm h using hn
    have inj : Function.Injective (fun f => (⟨u f,hm f⟩ : H)) := by
      intro f g e
      have he : u f = u g := congrArg Subtype.val e
      exact unique _ f g (h f) (he.symm ▸ h g)
    apply hc.not_ge
    simpa only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0] using mk_le_of_injective inj
  obtain ⟨f,hf⟩ := free
  have dec : Antitone (fun n => (Q f n).val) :=
    antitone_nat_of_succ_le fun n => inter_subset_left
  obtain ⟨Y,hy,v⟩ := pplus _ dec fun n => (Q f n).property
  have h : I.Positive (Y ∩ X) := by
    intro r
    apply hy
    have hfin : (Y \ X).Finite := by
      have hv := v 0
      change (Y \ X).Finite at hv
      exact hv
    exact I.subset_small (I.union_small r (fin _ hfin)) fun x m => by
      by_cases z : x ∈ X
      · exact Or.inl ⟨m,z⟩
      · exact Or.inr ⟨m,z⟩
  refine ⟨Y ∩ X,inter_subset_right,h,?_⟩
  intro u hu he agree
  apply hf u hu
  intro n
  obtain ⟨l,w⟩ := globalFork_code S H I fin split (Q f n).property h (f n)
    ((almostSubset_of_subset inter_subset_left).trans (v (n+1)))
  exact ⟨l.trans_le he,(agree _ l).trans w⟩

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

def GlobalBook.Follows (S : GlobalBook) (H : Set Tag) (t : Tag) : Prop :=
  ∀ j < t.stop,
    (t.path j = S.cut H t.path j ∨ t.path j = (S.cut H t.path j)ᶜ) ∧
    AlmostSubset t.carrier (t.path j)

structure GlobalSound (S : GlobalBook) (A : Set (Set ℕ)) (H : Set Tag) : Prop where
  ad : ADFamily A
  mem : ∀ t ∈ H, t.carrier ∈ A
  inj : Set.InjOn Tag.carrier H
  unique : UniqueEnds H
  follows : ∀ t ∈ H, S.Follows H t

private theorem global_miss_terminal {S : GlobalBook} {A : Set (Set ℕ)}
    {H : Set Tag} (v : GlobalSound S A H) (D : Path) {t : Tag} (h : t ∈ H)
    {j : GIndex} (l : j < t.stop) : (t.carrier ∩ Terminal H D j).Finite := by
  rcases (Terminal H D j).eq_empty_or_nonempty with e | ⟨x,u,m,w,q,_⟩
  · simp [e]
  rw [terminal_single v.unique m w q]
  exact v.ad.2 _ (v.mem t h) _ (v.mem u m) fun e =>
    l.ne (w.symm.trans (congrArg Tag.stop (v.inj m h e.symm)))

/-- The actual first exit is an ordinary finite-error boundary, including
the case when the earlier tag terminates on the candidate path. -/
theorem globalFirstExit {S : GlobalBook} {A : Set (Set ℕ)} {H : Set Tag}
    {D : Path} {i : GIndex} (v : GlobalSound S A H) (fresh : FreshAt H D i)
    (codes : ∀ j < i, D j = S.cut H D j ∨ D j = (S.cut H D j)ᶜ)
    {t : Tag} (h : t ∈ H) : ∃ j < i, Leaves H D j t.carrier := by
  let E := {j | j < i ∧ (t.stop = j ∨ t.path j ≠ D j)}
  have ne : E.Nonempty := by
    rcases lt_or_ge t.stop i with l | l
    · exact ⟨t.stop,l,Or.inl rfl⟩
    by_contra w
    exact fresh t h l fun j r => not_not.mp fun q => w ⟨j,r,Or.inr q⟩
  obtain ⟨j,hj,least⟩ := wellFounded_lt.has_min E ne
  have before : Agree t.path D j := fun k l => not_not.mp fun q =>
    least k ⟨l.trans hj.1,Or.inr q⟩ l
  have le : j ≤ t.stop := le_of_not_gt fun n =>
    least t.stop ⟨n.trans hj.1,Or.inl rfl⟩ n
  refine ⟨j,hj.1,?_,?_⟩
  · rcases le.eq_or_lt with e | l
    · exact almostSubset_of_subset fun _ r => Or.inr ⟨t,h,e.symm,before,r⟩
    have b := v.follows t h j l
    have eq := S.same_cut (H := H) before
    have neq : t.path j ≠ D j := hj.2.resolve_left l.ne'
    have r : t.path j = (D j)ᶜ := by
      have z := b.1
      rw [eq] at z
      rcases z with u | u <;> rcases codes _ hj.1 with w | w
      · exact (neq (u.trans w.symm)).elim
      · rw [u,w,compl_compl]
      · rw [u,w]
      · exact (neq (u.trans w.symm)).elim
    exact b.2.trans (almostSubset_of_subset (by rw [r]; exact subset_union_left))
  · intro k l
    have w := (v.follows t h k (l.trans_le le)).2
    rw [before k l] at w
    apply (w.union (global_miss_terminal v D h (l.trans_le le))).subset
    rintro _ ⟨a,q | q⟩
    · exact Or.inl ⟨a,q⟩
    · exact Or.inr ⟨a,q⟩

theorem globalTerminal_small {S : GlobalBook} {A : Set (Set ℕ)}
    {H : Set Tag} {I : SetIdeal ℕ}
    (v : GlobalSound S A H) (hs : ∀ a ∈ A, GlobalSmall I a)
    (D : Path) (i : GIndex) : GlobalSmall I (Terminal H D i) := by
  rcases (Terminal H D i).eq_empty_or_nonempty with e | ⟨x,t,h,w,l,_⟩
  · rw [e]; exact I.empty_small
  rw [terminal_single v.unique h w l]
  exact hs _ (v.mem _ h)

theorem globalExit_small {S : GlobalBook} {A : Set (Set ℕ)}
    {H : Set Tag} {I : SetIdeal ℕ}
    (v : GlobalSound S A H) (hs : ∀ a ∈ A, GlobalSmall I a)
    (split : S.FullSplit I H) {X : Set ℕ} (hx : I.Positive X)
    {i : GIndex} (l : i < globalStop S H I split hx) :
    GlobalSmall I (X ∩ exit H (globalAddress S H I X) i) := by
  apply I.subset_small
    (I.union_small (globalEarly_small S H I split hx l)
      (globalTerminal_small v hs (globalAddress S H I X) i))
  rintro _ ⟨a,b|b⟩
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr b

/-- The precisely local receiver required at a real fresh prefix: all listed
sets are actual exits or seed members, and only finite intersection is
requested. No new actor, fresh label, or global MAD conclusion is assumed. -/
def GlobalPrefixEscape (S : GlobalBook) (I : SetIdeal ℕ)
    (B : Set (Set ℕ)) (H : Set Tag) : Prop :=
  ∀ D i X, I.Positive X → S.Signed H D → FreshAt H D i →
    (∀ j < i, GlobalSmall I (X ∩ exit H D j)) →
    (∀ b ∈ B, GlobalSmall I (X ∩ b)) →
    ∃ a ⊆ X, I.Positive a ∧
      (∀ j < i, (a ∩ exit H D j).Finite) ∧
      (∀ b ∈ B, (a ∩ b).Finite)

def globalFamily (B : Set (Set ℕ)) (H : Set Tag) : Set (Set ℕ) :=
  B ∪ Tag.carrier '' H

/-- The fresh address is obtained from P+, independently of the local escape
theorem. Then actual first exits certify ordinary AD to every old actor. -/
theorem globalEscapingTag {S : GlobalBook} {B : Set (Set ℕ)}
    {H : Set Tag} {I : SetIdeal ℕ}
    (v : GlobalSound S (globalFamily B H) H)
    (hs : ∀ a ∈ globalFamily B H, GlobalSmall I a)
    (hc : #H < 𝔠) (fin : GlobalFiniteSmall I) (pplus : GlobalPPlus I)
    (split : S.FullSplit I H) (receive : GlobalPrefixEscape S I B H)
    {X : Set ℕ} (hx : I.Positive X) :
    ∃ t : Tag, t.carrier ⊆ X ∧ I.Positive t.carrier ∧ t.carrier.Infinite ∧
      t.carrier ∈ Orthogonal (globalFamily B H) ∧
      S.Follows H t ∧ FreshAt H t.path t.stop := by
  obtain ⟨Y,hY,hy,fresh⟩ := globalFreshAddress S H I fin pplus split hc hx
  let D := globalAddress S H I Y
  let i := globalStop S H I split hy
  have signed := globalAddress_signed S H I Y
  obtain ⟨a,sub,pos,out,seed⟩ := receive D i Y hy signed fresh
    (fun _ l => globalExit_small v hs split hy l)
    (fun b hb => I.subset_small (hs b (Or.inl hb)) inter_subset_right)
  have ai : a.Infinite := fun h => pos (fin _ h)
  have ort : a ∈ Orthogonal (globalFamily B H) := by
    rintro b (hb | ⟨t,ht,rfl⟩)
    · exact seed b hb
    obtain ⟨j,hj,leaves⟩ := globalFirstExit v fresh (fun j _ => signed j) ht
    apply ((out j hj).union leaves.1).subset
    rintro x ⟨ha,ht⟩
    by_cases hx : x ∈ exit H D j
    · exact Or.inl ⟨ha,hx⟩
    · exact Or.inr ⟨ht,hx⟩
  refine ⟨⟨a,i,D⟩,sub.trans hY,pos,ai,ort,?_,fresh⟩
  intro j hj
  refine ⟨signed j,(out j hj).subset ?_⟩
  rintro x ⟨a,b⟩
  exact ⟨a,Or.inl b⟩

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate
open SetIdeal

def globalMapIdeal {Z : Type} (J : SetIdeal Z) (f : Z → ℕ) : SetIdeal ℕ where
  Small p := J.Small (fun z => p (f z))
  empty_small := J.empty_small
  subset_small h hsub := J.subset_small h (fun z => hsub (f z))
  union_small h h' := J.union_small h h'

theorem globalMap_fin {Z : Type} {J : SetIdeal Z} {f : Z → ℕ}
    (h : ∀ n, J.Small (fun z => f z = n)) :
    GlobalFiniteSmall (globalMapIdeal J f) := by
  intro X hX
  change J.Small (fun z => f z ∈ X)
  exact small_finite_fibers h hX

/-- Local interfaces for the fixed source J. They are used only while the
actual partial AD family admits the candidate reduction. -/
def GlobalSourceReceiver {Z : Type} (S : GlobalBook) (J : SetIdeal Z)
    (B : Set (Set ℕ)) : Prop :=
  ∀ (H : Set Tag) (f : Z → ℕ),
    GlobalSound S (globalFamily B H) H → #H < 𝔠 →
    KatetovMap (generatedIdeal (globalFamily B H)) J f →
      GlobalPPlus (globalMapIdeal J f) ∧ S.FullSplit (globalMapIdeal J f) H ∧
        GlobalPrefixEscape S (globalMapIdeal J f) B H

structure GlobalNew {Z : Type} (S : GlobalBook) (J : SetIdeal Z)
    (B : Set (Set ℕ)) (H : Set Tag) (f : Z → ℕ) (t : Tag) : Prop where
  inf : t.carrier.Infinite
  orth : t.carrier ∈ Orthogonal (globalFamily B H)
  follow : S.Follows H t
  fresh : FreshAt H t.path t.stop
  hit : ¬ J.Small (fun z => f z ∈ t.carrier)

def GlobalStep {Z : Type} (S : GlobalBook) (J : SetIdeal Z)
    (B : Set (Set ℕ)) (H : Set Tag) (f : Z → ℕ) : Option Tag → Prop
  | none => ¬ KatetovMap (generatedIdeal (globalFamily B H)) J f
  | some t => GlobalNew S J B H f t

/-- An old defeated map is skipped, rather than adding a fictitious new
actor to a possibly maximal family. -/
theorem globalChooseStep {Z : Type} {S : GlobalBook} {J : SetIdeal Z}
    {B : Set (Set ℕ)} {H : Set Tag} (r : GlobalSourceReceiver S J B)
    (proper : J.IsProper) (v : GlobalSound S (globalFamily B H) H)
    (hc : #H < 𝔠) (f : Z → ℕ) : ∃ o, GlobalStep S J B H f o := by
  by_cases h : KatetovMap (generatedIdeal (globalFamily B H)) J f
  · obtain ⟨fin,small⟩ := katetovMap_generated_iff.mp h
    have hs (a) (ha : a ∈ globalFamily B H) : GlobalSmall (globalMapIdeal J f) a :=
      small a ha
    obtain ⟨pplus,split,receive⟩ := r H f v hc h
    have hp : (globalMapIdeal J f).Positive univ := by
      intro h
      apply proper
      exact J.subset_small h (fun _ _ => trivial)
    obtain ⟨t,_,hit,inf,orth,follow,fresh⟩ :=
      globalEscapingTag v hs hc (globalMap_fin fin) pplus split receive hp
    exact ⟨some t,⟨inf,orth,follow,fresh,hit⟩⟩
  · exact ⟨none,h⟩

def GlobalHistory (f : CIndex → Option Tag) (T : Set CIndex) : Set Tag :=
  {t | ∃ i ∈ T, f i = some t}

theorem globalHistory_small (f : CIndex → Option Tag) (i : CIndex) :
    #(GlobalHistory f (Iio i)) < 𝔠 := by
  have h : #(GlobalHistory f (Iio i)) ≤ #(f '' Iio i) := by
    apply mk_le_of_injective (f := fun t : GlobalHistory f (Iio i) =>
      (⟨some t.val,by
        obtain ⟨j,hj,he⟩ := t.property
        exact ⟨j,hj,he⟩⟩ : f '' Iio i))
    intro t u e
    exact Subtype.ext (Option.some.inj (congrArg Subtype.val e))
  exact h.trans_lt (mk_image_le.trans_lt (lt_ord.mp (Ordinal.typein_lt_self i)))

theorem globalHistory_mono (f : CIndex → Option Tag) {T U : Set CIndex}
    (h : T ⊆ U) : GlobalHistory f T ⊆ GlobalHistory f U := by
  rintro t ⟨i,hi,eq⟩
  exact ⟨i,h hi,eq⟩

/-- Soundness at arbitrary actual downward-closed histories, including limit
stages. Freshness prevents any new terminal from changing an earlier read. -/
theorem globalSound_history {Z : Type} {S : GlobalBook} {J : SetIdeal Z}
    {B : Set (Set ℕ)} (hb : ADFamily B)
    {f : CIndex → Option Tag} {q : CIndex → Z → ℕ}
    (T : Set CIndex)
    (closed : ∀ {j k}, j ∈ T → k < j → k ∈ T)
    (prev : ∀ j ∈ T, GlobalStep S J B (GlobalHistory f (Iio j)) (q j) (f j)) :
    GlobalSound S (globalFamily B (GlobalHistory f T)) (GlobalHistory f T) := by
  have born {j : CIndex} {t : Tag} (hj : j ∈ T) (ht : f j = some t) :
      GlobalNew S J B (GlobalHistory f (Iio j)) (q j) t := by
    have h := prev j hj
    rw [ht] at h
    exact h
  have distinct {j k : CIndex} {t u : Tag} (hj : j ∈ T) (hk : k ∈ T)
      (hjk : j < k) (ht : f j = some t) (hu : f k = some u) :
      u.carrier ≠ t.carrier := by
    have h := (born hk hu).orth _ (Or.inr
      (mem_image_of_mem Tag.carrier ⟨j,hjk,ht⟩))
    intro eq
    rw [← eq,inter_self] at h
    exact (born hk hu).inf h
  have ad : ADFamily (globalFamily B (GlobalHistory f T)) := by
    constructor
    · rintro a (ha | ⟨t,⟨j,hj,ht⟩,rfl⟩)
      · exact hb.1 _ ha
      · exact (born hj ht).inf
    · rintro a (ha | ⟨t,⟨j,hj,ht⟩,rfl⟩) b (hb' | ⟨u,⟨k,hk,hu⟩,rfl⟩) ne
      · exact hb.2 _ ha _ hb' ne
      · rw [inter_comm]
        exact (born hk hu).orth _ (Or.inl ha)
      · exact (born hj ht).orth _ (Or.inl hb')
      · rcases lt_trichotomy j k with lt | eq | gt
        · rw [inter_comm]
          exact (born hk hu).orth _ (Or.inr (mem_image_of_mem Tag.carrier ⟨j,lt,ht⟩))
        · subst k
          exact (ne (congrArg Tag.carrier (Option.some.inj (ht.symm.trans hu)))).elim
        · exact (born hj ht).orth _ (Or.inr (mem_image_of_mem Tag.carrier ⟨k,gt,hu⟩))
  refine ⟨ad,fun _ h => Or.inr (mem_image_of_mem _ h),?_,?_,?_⟩
  · rintro t ⟨j,hj,ht⟩ u ⟨k,hk,hu⟩ eq
    rcases lt_trichotomy j k with lt | eq' | gt
    · exact ((distinct hj hk lt ht hu) eq.symm).elim
    · subst k
      exact Option.some.inj (ht.symm.trans hu)
    · exact ((distinct hk hj gt hu ht) eq).elim
  · rintro t ⟨j,hj,ht⟩ u ⟨k,hk,hu⟩ eq agree
    rcases lt_trichotomy j k with lt | eq' | gt
    · exact ((born hk hu).fresh t ⟨j,lt,ht⟩ eq.ge
        (fun m hm => agree m (hm.trans_le eq.ge))).elim
    · subst k
      exact Option.some.inj (ht.symm.trans hu)
    · exact ((born hj ht).fresh u ⟨k,gt,hu⟩ eq.le
        (fun m hm => (agree m hm).symm)).elim
  · rintro t ⟨j,hj,ht⟩ i hi
    have stable (m) (hm : m < i) :
        Terminal (GlobalHistory f (Iio j)) t.path m =
        Terminal (GlobalHistory f T) t.path m := by
      apply Subset.antisymm
      · rintro x ⟨u,hu,e,ag,hx⟩
        exact ⟨u,globalHistory_mono f (fun _ h => closed hj h) hu,e,ag,hx⟩
      rintro x ⟨u,⟨k,hk,hu⟩,e,ag,hx⟩
      rcases lt_trichotomy k j with lt | eq | gt
      · exact ⟨u,⟨k,lt,hu⟩,e,ag,hx⟩
      · subst k
        have et : t = u := Option.some.inj (ht.symm.trans hu)
        exact ((hm.trans hi).ne (et ▸ e.symm)).elim
      · have hle : u.stop ≤ t.stop := le_of_lt (e ▸ hm.trans hi)
        apply False.elim
        apply (born hk hu).fresh t ⟨j,gt,ht⟩ hle
        intro n hn
        exact (ag n (e ▸ hn)).symm
    have w := (born hj ht).follow i hi
    rwa [← S.congr (H := GlobalHistory f (Iio j)) (K := GlobalHistory f T)
      (D := t.path) (E := t.path) (fun _ _ => rfl) stable]

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate
open SetIdeal

def GlobalSmallFamilyEscape (I : SetIdeal ℕ) : Prop :=
  ∀ X : Set ℕ, I.Positive X → ∀ F : Set (Set ℕ),
    #F < min boundingNumber R0.splittingNumber →
    (∀ W ∈ F, GlobalSmall I (X ∩ W)) →
    ∃ Y ⊆ X, I.Positive Y ∧ ∀ W ∈ F, (Y ∩ W).Finite

def GlobalDirectedEscape (I : SetIdeal ℕ) : Prop :=
  ∀ X : Set ℕ, I.Positive X → ∀ F : Set (Set ℕ),
    GlobalDirected F →
    (∀ W ∈ F, GlobalSmall I (X ∩ W)) →
    ∃ Y ⊆ X, I.Positive Y ∧ ∀ W ∈ F, (Y ∩ W).Finite

/-- All local extraction is now split into source mathematics and the actual
prefix timetable. Countably many closed/small chunks are handled by true
decreasing refinement and source P+. -/
theorem globalPrefixEscape_of_chunks (S : GlobalSchedule) (I : SetIdeal ℕ)
    (F : BIndex → ℕ → ℕ) (B : Set (Set ℕ)) (H : Set Tag)
    (chunks : S.PrefixChunks F) (hB : B.Countable)
    (fin : GlobalFiniteSmall I) (pp : GlobalPPlus I)
    (head : GlobalHeadCapture I F) (sm : GlobalSmallFamilyEscape I)
    (dir : GlobalDirectedEscape I) :
    GlobalPrefixEscape S.toBook I B H := by
  classical
  intro D i X hp signed fresh hs hseed
  obtain ⟨C,inc,covers,cases⟩ := chunks i
  have seedCard : #B < min boundingNumber R0.splittingNumber :=
    (le_aleph0_iff_set_countable.mpr hB).trans_lt
      (lt_min aleph0_lt_boundingNumber aleph0_lt_splittingNumber)
  obtain ⟨Z,zsub,zpos,zavoid⟩ := sm X hp B seedCard hseed
  let V := {Y : Set ℕ // Y ⊆ X ∧ I.Positive Y}
  have step (n : ℕ) (v : V) :
      ∃ u : V, u.val ⊆ v.val ∧
        ∀ W ∈ GlobalGuards H D (C n), (u.val ∩ W).Finite := by
    have hsmall : ∀ W ∈ GlobalGuards H D (C n), GlobalSmall I (v.val ∩ W) := by
      rintro _ ⟨j,hj,rfl⟩
      exact I.subset_small (hs j (inc n hj)) (inter_subset_inter_left _ v.property.1)
    have got : ∃ Y ⊆ v.val, I.Positive Y ∧
        ∀ W ∈ GlobalGuards H D (C n), (Y ∩ W).Finite := by
      rcases cases n with cl | smc
      · have hd := global_directed_of_closed_head_chunk S I F head H D (C n)
          X hp cl (fun j _ => signed j) (fun j hj => hs j (inc n hj))
        exact dir v.val v.property.2 _ hd hsmall
      · have hc : #(GlobalGuards H D (C n)) < min boundingNumber R0.splittingNumber :=
          mk_image_le.trans_lt smc
        exact sm v.val v.property.2 _ hc hsmall
    obtain ⟨Y,Ysub,Ypos,Yavoid⟩ := got
    exact ⟨⟨Y,Ysub.trans v.property.1,Ypos⟩,Ysub,Yavoid⟩
  choose next nextSub nextAvoid using step
  let v : ℕ → V := Nat.rec ⟨Z,zsub,zpos⟩ next
  have dec : Antitone (fun n => (v n).val) :=
    antitone_nat_of_succ_le fun n => nextSub n (v n)
  obtain ⟨R,Rpos,Rsub⟩ := pp _ dec (fun n => (v n).property.2)
  let Y := R ∩ Z
  have Ypos : I.Positive Y := by
    intro h
    apply Rpos
    have hfin : (R \ Z).Finite := by
      have e := Rsub 0
      change (R \ Z).Finite at e
      exact e
    exact I.subset_small (I.union_small h (fin _ hfin)) fun x hx => by
      by_cases h : x ∈ Z
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  refine ⟨Y,inter_subset_right.trans zsub,Ypos,?_,?_⟩
  · intro j hj
    obtain ⟨n,hn⟩ := covers j hj
    have h := nextAvoid n (v n) (exit H D j) ⟨j,hn,rfl⟩
    change ((v (n+1)).val ∩ exit H D j).Finite at h
    apply ((Rsub (n+1)).union h).subset
    rintro x ⟨⟨a,b⟩,c⟩
    by_cases e : x ∈ (v (n+1)).val
    · exact Or.inr ⟨e,c⟩
    · exact Or.inl ⟨a,e⟩
  · intro b hb
    exact (zavoid b hb).subset (inter_subset_inter_left _ inter_subset_right)

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate
open SetIdeal PcfProject.Ideal

/-- An actual continuum recursion over the candidate maps, maintaining the
same immutable tag book at every limit. The only hypotheses not proved by
this theorem are the fixed source's local receiver, not a global endpoint. -/
theorem global_run {Z : Type} (S : GlobalBook) (J : SetIdeal Z)
    (proper : J.IsProper) (maps : #(Z → ℕ) ≤ 𝔠)
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B)
    (r : GlobalSourceReceiver S J B) :
    ∃ A, B ⊆ A ∧ R0.AlmostDisjoint A ∧ ¬ Katetov (generatedIdeal A) J := by
  classical
  obtain ⟨q,hq⟩ := continuum_schedule (Z → ℕ) maps
  have pick (i : CIndex) (g : CIndex → Option Tag) :
      ∃ o, GlobalSound S (globalFamily B (GlobalHistory g (Iio i)))
        (GlobalHistory g (Iio i)) →
        GlobalStep S J B (GlobalHistory g (Iio i)) (q i) o := by
    by_cases h : GlobalSound S (globalFamily B (GlobalHistory g (Iio i)))
        (GlobalHistory g (Iio i))
    · obtain ⟨o,ho⟩ := globalChooseStep r proper h (globalHistory_small g i) (q i)
      exact ⟨o,fun _ => ho⟩
    · exact ⟨none,fun e => (h e).elim⟩
  let before (i : CIndex) (g : ∀ j, j < i → Option Tag) : CIndex → Option Tag :=
    fun j => if h : j < i then g j h else none
  let f := wellFounded_lt.fix (C := fun _ : CIndex => Option Tag)
    fun i g => (pick i (before i g)).choose
  have prev (i : CIndex) : GlobalStep S J B (GlobalHistory f (Iio i)) (q i) (f i) := by
    have wf : WellFounded ((· < ·) : CIndex → CIndex → Prop) := wellFounded_lt
    induction i using wf.induction with
    | h i ih =>
      let g := before i (fun j _ => f j)
      have eq : f i = (pick i g).choose := WellFounded.fix_eq _ _ _
      have hist : GlobalHistory g (Iio i) = GlobalHistory f (Iio i) := by
        ext t
        constructor
        · rintro ⟨j,lj,eq⟩
          have l : j < i := lj
          exact ⟨j,lj,by simpa only [g,before,dite_eq_left l] using eq⟩
        · rintro ⟨j,lj,eq⟩
          have l : j < i := lj
          exact ⟨j,lj,by simpa only [g,before,dite_eq_left l] using eq⟩
      have ok : GlobalSound S (globalFamily B (GlobalHistory g (Iio i)))
          (GlobalHistory g (Iio i)) := by
        rw [hist]
        exact globalSound_history hb.2 (f := f) (q := q) (Iio i)
          (fun l z => lt_trans z l) ih
      have a : GlobalStep S J B (GlobalHistory g (Iio i)) (q i) (f i) := by
        rw [eq]
        exact (pick i g).choose_spec ok
      rwa [hist] at a
  let A := globalFamily B (GlobalHistory f univ)
  have v : GlobalSound S A (GlobalHistory f univ) :=
    globalSound_history hb.2 univ (fun _ _ => mem_univ _) (fun i _ => prev i)
  refine ⟨A,subset_union_left,⟨hb.1.mono subset_union_left,v.ad⟩,?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨i,rfl⟩ := hq p
  have sub : globalFamily B (GlobalHistory f (Iio i)) ⊆ A :=
    union_subset_union_right _ (image_mono (globalHistory_mono f (subset_univ _)))
  have red := katetovMap_generated_iff.mp hp
  have old : KatetovMap (generatedIdeal (globalFamily B (GlobalHistory f (Iio i)))) J (q i) :=
    katetovMap_generated_iff.mpr ⟨red.1,fun a ha => red.2 _ (sub ha)⟩
  have st := prev i
  cases ho : f i with
  | none =>
    rw [ho] at st
    exact st old
  | some t =>
    rw [ho] at st
    have nt : GlobalNew S J B (GlobalHistory f (Iio i)) (q i) t := st
    exact nt.hit (red.2 _ (Or.inr (mem_image_of_mem _ ⟨i,mem_univ _,ho⟩)))

/-- Non-reducibility to an admissible fixed countable source also forces
ordinary maximality. This does not assume completeness or generic maximality. -/
theorem global_run_mad {Z : Type} (S : GlobalBook) (J : SetIdeal Z)
    (proper : J.IsProper) (maps : #(Z → ℕ) ≤ 𝔠)
    (embed : Nonempty (Z ↪ ℕ))
    (fin : ∀ X : Set Z, X.Finite → J.Small (fun z => z ∈ X))
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B)
    (r : GlobalSourceReceiver S J B) :
    ∃ A, B ⊆ A ∧ MAD A ∧ ¬ Katetov (generatedIdeal A) J := by
  obtain ⟨A,sub,ha,hK⟩ := global_run S J proper maps hb r
  refine ⟨A,sub,⟨ha,?_⟩,hK⟩
  intro X hi
  by_contra! hn
  obtain ⟨e⟩ := embed
  let d := hi.natEmbedding X
  let f (z : Z) := (d (e z)).val
  have inj : Function.Injective f :=
    Subtype.val_injective.comp (d.injective.comp e.injective)
  apply hK
  refine ⟨f,katetovMap_generated_iff.mpr ⟨?_,?_⟩⟩
  · intro n
    exact fin _ ((finite_singleton n).preimage inj.injOn)
  intro a ha
  have h : (X ∩ a).Finite := hn a ha
  exact fin _ ((h.preimage inj.injOn).subset fun z hz => ⟨(d (e z)).property,hz⟩)

end Formalizations.MeetingMAD
