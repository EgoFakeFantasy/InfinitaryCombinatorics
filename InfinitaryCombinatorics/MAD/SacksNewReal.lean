import InfinitaryCombinatorics.MAD.SacksTrace
import InfinitaryCombinatorics.Forcing.SacksReal
import InfinitaryCombinatorics.Filters.Points
import InfinitaryCombinatorics.Forcing.CohenNames

/-! Every forcing adding a new real destroys each admissible ideal
Katětov reducible to the Sacks trace. We use Boolean names throughout.
No chain condition, nonzero countable meet or external absoluteness
principle is assumed. -/
namespace InfinitaryCombinatorics.Forcing.Sacks

open Set SetIdeal Invariants

variable {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → Bool → B} {p : B}

/-- Below p the binary name does not equal any ground real. -/
def Fresh (v : ℕ → Bool → B) (p : B) : Prop :=
  ∀ x : Space, p ≤ (⨅ n, v n (x n))ᶜ

/-- The Boolean value of having this finite initial segment. -/
noncomputable def word (v : ℕ → Bool → B) : List Bool → B
  | [] => ⊤
  | i :: s => word v s ⊓ v s.length i

theorem word_total (hv : PartitionName v) (n : ℕ) :
    (⨆ s : List Bool, ⨆ _ : s.length = n, word v s) = ⊤ := by
  induction n with
  | zero => exact top_unique (le_iSup_of_le [] (le_iSup_of_le rfl le_rfl))
  | succ n ih =>
    apply top_unique
    refine ih.ge.trans (iSup_le fun s => iSup_le fun h => ?_)
    rw [← inf_top_eq (word v s),← hv.1 s.length,inf_iSup_eq]
    exact iSup_le fun i => le_iSup_of_le (i :: s) (le_iSup_of_le (congrArg Nat.succ h) le_rfl)

/-- If a fresh real is forced to pass all these tests, then a ground
branch outside any prescribed countable exceptional set passes them.
Decide one coordinate and require disagreement with one more exceptional
branch at each step. -/
theorem ground_branch (hv : PartitionName v) (pos : p ≠ ⊥) (new : Fresh v p)
    {Y : Set Space} (small : Y.Countable) {test : ℕ → List Bool → Prop}
    (h : ∀ n, p ≤ ⨆ s, ⨆ _ : test n s, word v s) :
    ∃ x : Space, x ∉ Y ∧ ∀ n, ∃ m, test n (PiNat.res x m) := by
  classical
  obtain ⟨y,hy⟩ := (small.insert (fun _ => false)).exists_eq_range (insert_nonempty _ _)
  let Q := {r : B // r ≠ ⊥ ∧ r ≤ p}
  have step (n : ℕ) (r : Q) :
      ∃ q : Q, q.val ≤ r.val ∧ (∃ i, q.val ≤ (v i (y n i))ᶜ) ∧
        (∃ s, test n s ∧ q.val ≤ word v s) ∧ ∃ j, q.val ≤ v n j := by
    have diff := r.property.2.trans (new (y n))
    rw [compl_iInf] at diff
    obtain ⟨i,nz⟩ := compatible_piece r.property.1 diff
    have u : r.val ⊓ (v i (y n i))ᶜ ≤ p := inf_le_left.trans r.property.2
    obtain ⟨s,hs⟩ := compatible_piece nz (u.trans (h n))
    obtain ⟨ts,ns⟩ := positive_inf_join hs
    obtain ⟨m,hm⟩ := hv.possible ns n
    exact ⟨⟨_,hm,inf_le_left.trans (inf_le_left.trans u)⟩,
      inf_le_left.trans (inf_le_left.trans inf_le_left),
      ⟨i,inf_le_left.trans (inf_le_left.trans inf_le_right)⟩,
      ⟨s,ts,inf_le_left.trans inf_le_right⟩,m,inf_le_right⟩
  choose nxt hn using step
  let q : ℕ → Q := Nat.rec (motive := fun _ => Q) ⟨p,pos,le_rfl⟩ nxt
  have anti : Antitone (fun n => (q n).val) :=
    antitone_nat_of_succ_le fun n => (hn n (q n)).1
  choose x hx using fun n => (hn n (q n)).2.2.2
  have compat (r i) : (q r).val ⊓ v i (x i) ≠ ⊥ := by
    have hi : (q (i+1)).val ≤ v i (x i) := hx i
    exact fun e => (q (max r (i+1))).property.1 (bot_unique ((le_inf
      (anti (le_max_left _ _)) ((anti (le_max_right _ _)).trans hi)).trans_eq e))
  have agree (r i : ℕ) (a : Bool) (ha : (q r).val ≤ v i a) : x i = a := by
    by_contra ne
    exact compat r i (bot_unique ((inf_le_inf_right _ ha).trans_eq (hv.2 i _ _ (Ne.symm ne))))
  have correct (r : ℕ) (s : List Bool) (le : (q r).val ≤ word v s) :
      PiNat.res x s.length = s := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [List.length_cons,PiNat.res_succ,agree r _ _ (le.trans inf_le_right),
        ih (le.trans inf_le_left)]
  refine ⟨x,?_,?_⟩
  · intro mem
    obtain ⟨n,e⟩ := show x ∈ range y from hy ▸ mem_insert_of_mem _ mem
    obtain ⟨i,l⟩ := (hn n (q n)).2.1
    have le : (q (n+1)).val ≤ (v i (x i))ᶜ := by rw [← e]; exact l
    exact compat (n+1) i (disjoint_iff.mp (le_compl_iff_disjoint_right.mp le))
  intro n
  obtain ⟨s,ts,le⟩ := (hn n (q n)).2.2.1
  exact ⟨s.length,by rw [correct (n+1) s le]; exact ts⟩

/-- A fresh real avoids unbounded scores along any countable trace. -/
theorem trace_avoidance (hv : PartitionName v)
    (new : Fresh v p) {W : Set (List Bool)}
    (hW : trace.Small (· ∈ W)) (score : List Bool → ℕ) :
    p ⊓ (⨅ n, ⨆ s ∈ W, ⨆ _ : n ≤ score s, word v s) = ⊥ := by
  by_contra nz
  obtain ⟨x,out,hit⟩ := ground_branch hv nz (fun z => inf_le_left.trans (new z))
    (trace_small.mp hW) (test := fun n s => s ∈ W ∧ n ≤ score s) (fun n =>
      inf_le_right.trans ((iInf_le _ n).trans
        (iSup_le fun s => iSup_le fun m => iSup_le fun u =>
          le_iSup_of_le s (le_iSup_of_le ⟨m,u⟩ le_rfl))))
  apply out
  intro m
  obtain ⟨c,hc⟩ := ((finite_lt_nat m).image (fun i => score (PiNat.res x i))).bddAbove
  obtain ⟨i,hW,hi⟩ := hit (c+1)
  exact ⟨i,le_of_not_gt (fun l => Nat.not_succ_le_self c
    (hi.trans (hc ⟨i,l,rfl⟩))),hW⟩

/-- Report all the labels of finite initial segments. -/
noncomputable def reports (v : ℕ → Bool → B) (k : List Bool → ℕ) (i : ℕ) : B :=
  ⨆ s, ⨆ _ : k s = i, word v s

variable {k : List Bool → ℕ}

theorem reports_finite (hv : PartitionName v)
    (new : Fresh v p)
    {a : Set ℕ} (ha : trace.Small (· ∈ (k ⁻¹' a : Set (List Bool)))) :
    p ≤ finiteOn (reports v k) a := by
  rw [finiteOn_eq,le_compl_iff_disjoint_right,disjoint_iff]
  refine bot_unique ((inf_le_inf_left p ?_).trans_eq (trace_avoidance hv new ha k))
  refine iInf_mono fun n => iSup_le fun i => iSup_le fun ni => ?_
  change reports v k i ⊓ checkSubset B a i ≤ _
  by_cases hi : i ∈ a
  · refine inf_le_left.trans (iSup_le fun s => iSup_le fun e => ?_)
    subst i
    exact le_iSup_of_le s (le_iSup_of_le hi (le_iSup_of_le ni le_rfl))
  simp [checkSubset,hi]

theorem reports_infinite (hv : PartitionName v)
    (new : Fresh v p)
    (hk : ∀ m, trace.Small (· ∈ (k ⁻¹' Iio m : Set (List Bool)))) :
    p ≤ infiniteValue (reports v k) := by
  refine le_iInf fun m => ?_
  let b := ⨆ i ≥ m, reports v k i
  suffices p ⊓ bᶜ = ⊥ from
    (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr this)).trans_eq (compl_compl _)
  refine bot_unique ((inf_le_inf_left p ?_).trans_eq
    (trace_avoidance hv new (hk m) List.length))
  refine le_iInf fun n => ?_
  rw [← inf_top_eq bᶜ,← word_total hv n,inf_iSup_eq]
  refine iSup_le fun s => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun e => ?_
  by_cases l : k s < m
  · exact le_iSup_of_le s (le_iSup_of_le l (le_iSup_of_le e.ge inf_le_right))
  have below : word v s ≤ b :=
    le_iSup_of_le (k s) (le_iSup_of_le (le_of_not_gt l)
      (le_iSup_of_le s (le_iSup_of_le rfl le_rfl)))
  exact ((inf_le_inf_left bᶜ below).trans_eq compl_inf_eq_bot).trans bot_le

/-- A local Boolean witness for destruction, with the same name for
all small ground sets of the ideal. -/
def Destroys (J : SetIdeal ℕ) (p : B) : Prop :=
  ∃ w : ℕ → B, p ≤ infiniteValue w ∧ ∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn w a

/-- Quantify over nontrivial complete Boolean algebras carrying a
binary partition name distinct from every ground branch. -/
def ByNewReal (J : SetIdeal ℕ) : Prop :=
  ∀ (C : Type) [CompleteBooleanAlgebra C] [Nontrivial C]
    (x : ℕ → Bool → C), PartitionName x → (∀ z : Space, (⨅ n, x n (z n)) = ⊥) →
      Destroys J (⊤ : C)

variable {J : SetIdeal ℕ}

theorem from_new_real (hj : Admissible J) (red : Katetov J trace)
    (hv : PartitionName v) (new : Fresh v p) :
    Destroys J p := by
  obtain ⟨f,hf⟩ := red
  exact ⟨reports v f,reports_infinite hv new
    (fun m => hf _ (hj.finite_small (finite_lt_nat m))),
    fun a ha => reports_finite hv new (hf _ ha)⟩

/-- Chodounský–Guzmán, Proposition 20. Local Sacks destruction yields
full destruction in every forcing adding a new binary sequence. -/
theorem sacks_iff_new_real (hj : Admissible J) :
    (∃ p : Algebra, p ≠ ⊥ ∧ Destroys J p) ↔ ByNewReal J := by
  constructor
  · rintro ⟨p,pos,v,inf,miss⟩ C _ _ x hx h
    exact from_new_real hj (trace_reduction pos inf miss) hx (fun x => by simp [h x])
  intro h
  exact ⟨⊤,top_ne_bot,h Algebra digit branch new_real⟩

theorem new_real_iff_trace (hj : Admissible J) :
    ByNewReal J ↔ Katetov J trace := by
  constructor
  · intro h
    obtain ⟨p,pos,v,inf,miss⟩ := (sacks_iff_new_real hj).mpr h
    exact trace_reduction pos inf miss
  intro red C _ _ x hx h
  exact from_new_real hj red hx (fun x => by simp [h x])

theorem sacks_iff_trace (hj : Admissible J) :
    (∃ p : Algebra, p ≠ ⊥ ∧ Destroys J p) ↔ Katetov J trace :=
  (sacks_iff_new_real hj).trans (new_real_iff_trace hj)

theorem sacks_local_iff_top (hj : Admissible J) :
    (∃ p : Algebra, p ≠ ⊥ ∧ Destroys J p) ↔ Destroys J (⊤ : Algebra) :=
  ⟨fun h => (sacks_iff_new_real hj).mp h Algebra digit branch new_real,
    fun h => ⟨⊤,top_ne_bot,h⟩⟩

/-- Apply the trace criterion without changing the family or silently
dropping the finite part of its generated ideal. -/
theorem mad_iff_trace {A : Set (Set ℕ)} (h : MAD A) :
    (∀ w : ℕ → Algebra, InfiniteName w → (⨅ a : A, finiteOn w a.val) = ⊥) ↔
      ¬ Katetov (generatedIdeal A) trace := by
  have hj : Admissible (generatedIdeal A) :=
    ⟨ideal_proper_of_infinite_ad h.1,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩
  constructor
  · intro preserve red
    obtain ⟨w,inf,fin⟩ := (new_real_iff_trace hj).mpr red Algebra digit branch new_real
    have hw := infiniteValue_iff.mp (top_unique inf)
    exact top_ne_bot (bot_unique ((le_iInf fun a : A =>
      fin a.val (inIdeal_of_mem a.property)).trans_eq (preserve w hw)))
  intro no w hw
  by_contra nz
  let p := ⨅ a : A, finiteOn w a.val
  have miss (a) (ha : a ∈ A) : p ≤ finiteOn w a := iInf_le _ (⟨a,ha⟩ : A)
  exact no ((sacks_iff_trace hj).mp ⟨p,nz,w,le_top.trans (infiniteValue_iff.mpr hw).ge,
    fun _ hs => finiteOn_ideal hs miss⟩)

/-- The binary name obtained by testing for zero in each coordinate
of a single ordinary Cohen name. -/
noncomputable def cohenBit (i : ℕ) (b : Bool) : Completion (Cohen.Poset ℕ) :=
  if b then Cohen.value i 0 else (Cohen.value i 0)ᶜ

theorem cohenBit_name : PartitionName cohenBit := by
  constructor
  · intro i
    rw [iSup_bool_eq]
    simp [cohenBit]
  rintro i (_|_) (_|_) ne <;> simp_all [cohenBit]

theorem cohenBit_fresh (x : Space) : (⨅ n, cohenBit n (x n)) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨i,hi⟩ := infinite_univ.exists_notMem_finset (Cohen.support p)
  have h := l.trans (iInf_le _ i)
  cases e : x i with
  | false =>
    obtain ⟨q,le,hq⟩ := Cohen.add hi.2 0
    have neg : cone q ≤ (Cohen.value i 0)ᶜ :=
      (cone_mono le).trans (by simpa [cohenBit,e] using h)
    exact cone_pos q (bot_unique ((le_inf (Cohen.decides hq) neg).trans inf_compl_eq_bot.le))
  | true =>
    obtain ⟨q,le,hq⟩ := Cohen.add hi.2 1
    have zero : cone q ≤ Cohen.value i 0 := (cone_mono le).trans (by simpa [cohenBit,e] using h)
    exact cone_pos q (bot_unique ((le_inf (Cohen.decides hq) zero).trans_eq
      (Cohen.exclusive i 1 0 one_ne_zero)))

/-- For the same ground-model MAD family, single-Cohen preservation
implies single-Sacks preservation. No tightness is assumed. -/
theorem of_cohen {A : Set (Set ℕ)} (ha : MAD A)
    (cohen : ∀ w : ℕ → Completion (Cohen.Poset ℕ), InfiniteName w →
      (⨅ a : A, finiteOn w a.val) = ⊥)
    {b : Algebra} {u : ℕ → Algebra} (inf : b ≤ infiniteValue u)
    (miss : ∀ a ∈ A, b ≤ finiteOn u a) : b = ⊥ := by
  by_contra pos
  have hj : Admissible (generatedIdeal A) :=
    ⟨ideal_proper_of_infinite_ad ha.1,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩
  obtain ⟨w,win,fin⟩ := (sacks_iff_new_real hj).mp
    ⟨b,pos,u,inf,fun _ hs => finiteOn_ideal hs miss⟩ _ cohenBit cohenBit_name cohenBit_fresh
  have hw := infiniteValue_iff.mp (top_unique win)
  exact top_ne_bot (bot_unique ((le_iInf fun a : A =>
    fin a.val (inIdeal_of_mem a.property)).trans_eq (cohen w hw)))

end InfinitaryCombinatorics.Forcing.Sacks
