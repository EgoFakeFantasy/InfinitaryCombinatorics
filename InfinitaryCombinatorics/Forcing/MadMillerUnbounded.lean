import InfinitaryCombinatorics.Forcing.MadMillerTrace
import InfinitaryCombinatorics.Forcing.MadMillerBranch
import InfinitaryCombinatorics.Filters.Points

/-! The converse trace test, in Boolean names. A real escaping every
ground bound gives a destruction name for each ideal reducible to the
Miller trace. No generic extension, Borel absoluteness axiom, countable
chain condition or countable distributivity is assumed. -/
namespace InfinitaryCombinatorics.Forcing.MadMiller

open Set SetIdeal Invariants

variable {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → ℕ → B} {p : B}

/-- The name follows this finite string. -/
noncomputable def word (v : ℕ → ℕ → B) : List ℕ → B
  | [] => ⊤
  | i :: s => word v s ⊓ v s.length i

theorem word_total (hv : PartitionName v) (n : ℕ) :
    (⨆ s : List ℕ, ⨆ _ : s.length = n, word v s) = ⊤ := by
  induction n with
  | zero => exact top_unique (le_iSup_of_le [] (le_iSup_of_le rfl le_rfl))
  | succ n ih =>
    apply top_unique
    refine ih.ge.trans (iSup_le fun s => iSup_le fun h => ?_)
    rw [← inf_top_eq (word v s),← hv.1 s.length,inf_iSup_eq]
    exact iSup_le fun i => le_iSup_of_le (i :: s) (le_iSup_of_le (congrArg Nat.succ h) le_rfl)

/-- Decide one oversized coordinate, after any given cutoff. -/
private theorem choose_large (hv : PartitionName v) {g : ℕ → ℕ}
    (hp : p ≠ ⊥) (overshoot : p ≤ (leStar v (checkName B g))ᶜ) (n : ℕ) :
    ∃ i ≥ n, ∃ j > g i, p ⊓ v i j ≠ ⊥ := by
  rw [leStar_ground_right hv,compl_iSup] at overshoot
  have l := overshoot.trans (iInf_le _ n)
  simp only [compl_iInf] at l
  obtain ⟨i,hi⟩ := compatible_piece hp l
  obtain ⟨ni,nz⟩ := positive_inf_join hi
  obtain ⟨j,hj⟩ := hv.possible nz i
  refine ⟨i,ni,j,lt_of_not_ge ?_,fun e => hj
    (bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq e))⟩
  intro h
  have small : v i j ≤ belowAt v i (g i) := le_iSup_of_le j (le_iSup_of_le h le_rfl)
  exact hj (bot_unique ((inf_le_inf inf_le_right small).trans compl_inf_eq_bot.le))

/-- Only countably many tests are met here. Their finite decisions
determine an ordinary ground path; we never take an infinite meet of
the decreasing nonzero conditions and assume it remains nonzero. -/
private theorem realize (hv : PartitionName v) {g : ℕ → ℕ} (hp : p ≠ ⊥)
    (overshoot : p ≤ (leStar v (checkName B g))ᶜ)
    {test : ℕ → List ℕ → Prop} (h : ∀ n, p ≤ ⨆ s, ⨆ _ : test n s, word v s) :
    ∃ x, (¬ EventuallyLE x g) ∧ ∀ n, ∃ m, test n (path x m) := by
  classical
  let Q := {r : B // r ≠ ⊥ ∧ r ≤ p}
  have step (n : ℕ) (r : Q) :
      ∃ q : Q, q.val ≤ r.val ∧ (∃ i ≥ n, ∃ j > g i, q.val ≤ v i j) ∧
        (∃ s, test n s ∧ q.val ≤ word v s) ∧ ∃ j, q.val ≤ v n j := by
    obtain ⟨i,l,j,lt,nz⟩ := choose_large hv r.property.1 (r.property.2.trans overshoot) n
    have u : r.val ⊓ v i j ≤ p := inf_le_left.trans r.property.2
    obtain ⟨s,hs⟩ := compatible_piece nz (u.trans (h n))
    obtain ⟨ts,ns⟩ := positive_inf_join hs
    obtain ⟨m,hm⟩ := hv.possible ns n
    exact ⟨⟨_,hm,inf_le_left.trans (inf_le_left.trans u)⟩,
      inf_le_left.trans (inf_le_left.trans inf_le_left),
      ⟨i,l,j,lt,inf_le_left.trans (inf_le_left.trans inf_le_right)⟩,
      ⟨s,ts,inf_le_left.trans inf_le_right⟩,m,inf_le_right⟩
  choose nxt hn using step
  let q : ℕ → Q := Nat.rec (motive := fun _ => Q) ⟨p,hp,le_rfl⟩ nxt
  have anti : Antitone (fun n => (q n).val) :=
    antitone_nat_of_succ_le fun n => (hn n (q n)).1
  choose x hx using fun n => (hn n (q n)).2.2.2
  have agree (r i a : ℕ) (ha : (q r).val ≤ v i a) : x i = a := by
    by_contra ne
    have hi : (q (i+1)).val ≤ v i (x i) := hx i
    exact (q (max r (i+1))).property.1 (bot_unique ((le_inf
      ((anti (le_max_right r (i+1))).trans hi) ((anti (le_max_left r (i+1))).trans ha)).trans_eq
      (hv.2 i _ _ ne)))
  have correct (r : ℕ) (s : List ℕ) (le : (q r).val ≤ word v s) :
      path x s.length = s := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [List.length_cons,path,agree r _ _ (le.trans inf_le_right),ih (le.trans inf_le_left)]
  refine ⟨x,?_,?_⟩
  · rintro ⟨n,l⟩
    obtain ⟨i,ni,j,lt,e⟩ := (hn n (q n)).2.1
    exact lt.not_ge ((agree (n+1) i j e) ▸ l i ni)
  intro n
  obtain ⟨s,ts,le⟩ := (hn n (q n)).2.2.1
  exact ⟨s.length,by rw [correct (n+1) s le]; exact ts⟩

/-- A small trace cannot be hit at arbitrarily high scores along an
unbounded name. Scores can be lengths or labels, and repeated labels
are allowed. The threshold may depend on the Boolean condition. -/
theorem trace_avoidance (hv : PartitionName v)
    (ub : ∀ g, p ≤ (leStar v (checkName B g))ᶜ) {W : Set (List ℕ)}
    (hW : trace.Small (· ∈ W)) (score : List ℕ → ℕ) :
    p ⊓ (⨅ n, ⨆ s ∈ W, ⨆ _ : n ≤ score s, word v s) = ⊥ := by
  obtain ⟨g,hg⟩ := trace_small.mp hW
  by_contra nz
  obtain ⟨x,out,hit⟩ := realize hv nz (inf_le_left.trans (ub g))
    (test := fun n s => s ∈ W ∧ n ≤ score s) (fun n =>
      inf_le_right.trans ((iInf_le _ n).trans
        (iSup_le fun s => iSup_le fun m => iSup_le fun u =>
          le_iSup_of_le s (le_iSup_of_le ⟨m,u⟩ le_rfl))))
  apply out
  apply hg
  intro m
  obtain ⟨c,hc⟩ := ((finite_lt_nat m).image (fun i => score (path x i))).bddAbove
  obtain ⟨i,hW,hi⟩ := hit (c+1)
  exact ⟨i,le_of_not_gt (fun l => Nat.not_succ_le_self c
    (hi.trans (hc ⟨i,l,rfl⟩))),hW⟩

/-- Report all the labels of finite initial segments. -/
noncomputable def reports (v : ℕ → ℕ → B) (k : List ℕ → ℕ) (i : ℕ) : B :=
  ⨆ s, ⨆ _ : k s = i, word v s

variable {k : List ℕ → ℕ}

theorem reports_finite (hv : PartitionName v)
    (ub : ∀ g, p ≤ (leStar v (checkName B g))ᶜ)
    {a : Set ℕ} (ha : trace.Small (· ∈ (k ⁻¹' a : Set (List ℕ)))) :
    p ≤ finiteOn (reports v k) a := by
  rw [finiteOn_eq,le_compl_iff_disjoint_right,disjoint_iff]
  refine bot_unique ((inf_le_inf_left p ?_).trans_eq (trace_avoidance hv ub ha k))
  refine iInf_mono fun n => iSup_le fun i => iSup_le fun ni => ?_
  change reports v k i ⊓ checkSubset B a i ≤ _
  by_cases hi : i ∈ a
  · refine inf_le_left.trans (iSup_le fun s => iSup_le fun e => ?_)
    subst i
    exact le_iSup_of_le s (le_iSup_of_le hi (le_iSup_of_le ni le_rfl))
  simp [checkSubset,hi]

theorem reports_infinite (hv : PartitionName v)
    (ub : ∀ g, p ≤ (leStar v (checkName B g))ᶜ)
    (hk : ∀ m, trace.Small (· ∈ (k ⁻¹' Iio m : Set (List ℕ)))) :
    p ≤ infiniteValue (reports v k) := by
  refine le_iInf fun m => ?_
  let b := ⨆ i ≥ m, reports v k i
  suffices p ⊓ bᶜ = ⊥ from
    (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr this)).trans_eq (compl_compl _)
  refine bot_unique ((inf_le_inf_left p ?_).trans_eq
    (trace_avoidance hv ub (hk m) List.length))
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

/-- The universal implication in the destruction criterion, expressed
for nontrivial complete Boolean algebras. All names are ordinary
partition names of functions from the naturals to the naturals. -/
def ByUnbounded (J : SetIdeal ℕ) : Prop :=
  ∀ (C : Type) [CompleteBooleanAlgebra C] [Nontrivial C]
    (x : ℕ → ℕ → C), PartitionName x → (∀ g, leStar x (checkName C g) = ⊥) →
      Destroys J (⊤ : C)

variable {J : SetIdeal ℕ}

theorem from_unbounded (hj : Admissible J) (red : Katetov J trace)
    (hv : PartitionName v) (ub : ∀ g, p ≤ (leStar v (checkName B g))ᶜ) :
    Destroys J p := by
  obtain ⟨f,hf⟩ := red
  exact ⟨reports v f,reports_infinite hv ub
    (fun m => hf _ (hj.finite_small (finite_lt_nat m))),
    fun a ha => reports_finite hv ub (hf _ ha)⟩

/-- Chodounský–Guzmán, Proposition 21. The Miller witness can start on
any nonzero Boolean part; the resulting witness for an unbounded-real
forcing is global if the unbounded real is global. -/
theorem miller_iff_unbounded (hj : Admissible J) :
    (∃ p : Algebra, p ≠ ⊥ ∧ Destroys J p) ↔ ByUnbounded J := by
  constructor
  · rintro ⟨p,pos,v,inf,miss⟩ C _ _ x hx h
    exact from_unbounded hj (trace_reduction pos inf miss) hx (by simp [h])
  intro h
  exact ⟨⊤,top_ne_bot,h Algebra digit digit_name digit_unbounded⟩

theorem unbounded_iff_trace (hj : Admissible J) :
    ByUnbounded J ↔ Katetov J trace := by
  constructor
  · intro h
    obtain ⟨p,pos,v,inf,miss⟩ := (miller_iff_unbounded hj).mpr h
    exact trace_reduction pos inf miss
  intro red C _ _ x hx h
  exact from_unbounded hj red hx (by simp [h])

theorem miller_iff_trace (hj : Admissible J) :
    (∃ p : Algebra, p ≠ ⊥ ∧ Destroys J p) ↔ Katetov J trace :=
  (miller_iff_unbounded hj).trans (unbounded_iff_trace hj)

theorem miller_local_iff_top (hj : Admissible J) :
    (∃ p : Algebra, p ≠ ⊥ ∧ Destroys J p) ↔ Destroys J (⊤ : Algebra) :=
  ⟨fun h => (miller_iff_unbounded hj).mp h Algebra digit digit_name digit_unbounded,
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
    obtain ⟨w,inf,fin⟩ := (unbounded_iff_trace hj).mpr red Algebra digit digit_name digit_unbounded
    have hw := infiniteValue_iff.mp (top_unique inf)
    exact top_ne_bot (bot_unique ((le_iInf fun a : A =>
      fin a.val (inIdeal_of_mem a.property)).trans_eq (preserve w hw)))
  intro no w hw
  by_contra nz
  let p := ⨅ a : A, finiteOn w a.val
  have miss (a) (ha : a ∈ A) : p ≤ finiteOn w a := iInf_le _ (⟨a,ha⟩ : A)
  exact no ((miller_iff_trace hj).mp ⟨p,nz,w,le_top.trans (infiniteValue_iff.mpr hw).ge,
    fun _ hs => finiteOn_ideal hs miss⟩)

end InfinitaryCombinatorics.Forcing.MadMiller
