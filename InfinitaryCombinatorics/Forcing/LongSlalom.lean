import InfinitaryCombinatorics.Forcing.LongDomination
import InfinitaryCombinatorics.Forcing.LocalizerNames

/-! At a long limit a single response at each stage suffices for both
bounds. Map a proposed old response to a challenge beyond its ceiling.
A successful new response then has a ceiling escaping the old one. -/
namespace InfinitaryCombinatorics.Forcing.LongLimit
open Set Cardinal Invariants Invariants.Relational

variable {B I : Type} [CompleteBooleanAlgebra B] [LinearOrder I]
  {S : I → Type} [∀ i, CompleteBooleanAlgebra (S i)]
  {e : ∀ i, CompleteLatticeHom (S i) B}
  {E : ℕ → Type} [∀ n, Countable (E n)]

omit [LinearOrder I] [∀ n, Countable (E n)] in
private theorem map_earlier {i : I} (f : ∀ n, E n → ℕ) {v : ∀ n, E n → B}
    (old : ∀ n a, v n a ∈ range (e i)) :
    ∀ n a, mapName (E := fun _ => ℕ) f v n a ∈ range (e i) := by
  choose w hw using old
  intro n a
  refine ⟨mapName (E := fun _ => ℕ) f w n a,?_⟩
  simp only [mapName,event,map_iSup,hw]

omit [∀ n, Countable (E n)] in
private theorem escape_value (R : ∀ n, ℕ → E n → Prop) (cap : ∀ n, E n → ℕ)
    (bound : ∀ n a b, R n a b → a ≤ cap n b)
    {v w : ∀ n, E n → B} (hv : PartitionName v) (hw : PartitionName w)
    (hit : tailValue R (mapName (fun n a => cap n a + 1) w) v = ⊤) :
    tailValue R (mapName cap v) w = ⊥ := by
  by_contra nz
  have pos : tailValue R (mapName (fun n a => cap n a + 1) w) v ⊓
      tailValue R (mapName cap v) w ≠ ⊥ := by rwa [hit,top_inf_eq]
  unfold tailValue at pos
  rw [iSup_inf_eq] at pos
  obtain ⟨k,hk⟩ := positive_join pos
  rw [inf_iSup_eq] at hk
  obtain ⟨l,hl⟩ := positive_join hk
  let n := max k l
  obtain ⟨a,ha⟩ := hv.possible hl n
  obtain ⟨b,hb⟩ := hw.possible ha n
  have high : R n (cap n b + 1) a := by
    by_contra bad
    apply hb
    apply bot_unique
    refine (le_inf (le_inf (inf_le_right.trans (le_mapName (E := fun _ => ℕ)
      (fun i x => cap i x + 1) w n b)) (inf_le_left.trans inf_le_right)) ?_).trans inf_compl_eq_bot.le
    exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
      ((iInf_le _ n).trans ((iInf_le _ (le_max_left _ _)).trans
        ((iInf_le _ _).trans ((iInf_le _ _).trans (iInf_le _ bad)))))))
  have low : R n (cap n a) b := by
    by_contra bad
    apply hb
    apply bot_unique
    refine (le_inf (le_inf (inf_le_left.trans (inf_le_right.trans
      (le_mapName (E := fun _ => ℕ) cap v n a))) inf_le_right) ?_).trans inf_compl_eq_bot.le
    exact inf_le_left.trans (inf_le_left.trans (inf_le_right.trans
      ((iInf_le _ n).trans ((iInf_le _ (le_max_right _ _)).trans
        ((iInf_le _ _).trans ((iInf_le _ _).trans (iInf_le _ bad)))))))
  exact Nat.not_succ_le_self _ ((bound _ _ _ high).trans (bound _ _ _ low))

theorem ceiling_pair (h : LongLimit e) (R : ∀ n, ℕ → E n → Prop) (cap : ∀ n, E n → ℕ)
    (bound : ∀ n a b, R n a b → a ≤ cap n b)
    (answer : ∀ i, ∃ y : ∀ n, E n → B, PartitionName y ∧
      ∀ x, PartitionName x → (∀ n a, x n a ∈ range (e i)) → tailValue R x y = ⊤) :
    TailPair B R (Order.cof I) (Order.cof I) := by
  refine h.tail_pair R answer fun i => ?_
  obtain ⟨v,hv,hit⟩ := answer i
  refine ⟨_,hv.map (E := fun _ => ℕ) cap,fun w hw old => escape_value R cap bound hv hw ?_⟩
  exact hit _ (hw.map (E := fun _ => ℕ) (fun n a => cap n a + 1))
    (map_earlier (e := e) (i := i) _ old)

theorem dominating_pair (h : LongLimit e)
    (answer : ∀ i, ∃ y : ℕ → ℕ → B, PartitionName y ∧
      ∀ x, PartitionName x → (∀ n a, x n a ∈ range (e i)) → leStar x y = ⊤) :
    BoundingValue PartitionName PartitionName (leStar (B := B)) (Order.cof I) ∧
    DominatingValue PartitionName PartitionName (leStar (B := B)) (Order.cof I) :=
  h.ceiling_pair (E := fun _ => ℕ) (fun _ => (· ≤ ·)) (fun _ => id)
    (fun _ _ _ le => le) answer

theorem localization (h : LongLimit e) (width : ℕ → ℕ)
    (capture : ∀ i, ∃ y : ∀ n, NatSlot width n → B, PartitionName y ∧
      ∀ x, PartitionName x → (∀ n a, x n a ∈ range (e i)) →
        tailValue (caught width) x y = ⊤) :
    TailPair B (caught width) (Order.cof I) (Order.cof I) ∧
    BoundingValue PartitionName PartitionName (leStar (B := B)) (Order.cof I) ∧
    DominatingValue PartitionName PartitionName (leStar (B := B)) (Order.cof I) := by
  have bound (n a b) (m : caught width n a b) : a ≤ Localizer.highest width n b :=
    Finset.le_sup (f := id) m
  refine ⟨h.ceiling_pair _ _ bound capture,h.dominating_pair fun i => ?_⟩
  obtain ⟨v,hv,hit⟩ := capture i
  refine ⟨_,hv.map (E := fun _ => ℕ) (Localizer.highest width),fun x hx old =>
    Localizer.leStar_of_caught hv (hit x hx old)⟩

end InfinitaryCombinatorics.Forcing.LongLimit
