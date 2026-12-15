import InfinitaryCombinatorics.MAD.PsiCompatible
import InfinitaryCombinatorics.MAD.VietorisFI

/-!
# Meeting an orthogonal set without disturbing earlier tests

Lemma 7.7. A free ultrafilter containing X chooses the orientation
of each old separator. The cells on that branch witness positivity
of every outstanding positive-side test. Apply the existing diagonal
lemma simultaneously to X and to these tests, deleting old members
at each finite stage.
-/

namespace InfinitaryCombinatorics.MADTheory.PsiRepair

open Set Filter TBE.MADSlicing

variable {A : Set (Set ℕ)} {P : Set Pair} {X : Set ℕ} {u : Ultrafilter ℕ}

def branch (P : Set Pair) (u : Ultrafilter ℕ) :=
  {s | Cell P s ∧ s ∈ u}

def targets (P : Set Pair) (u : Ultrafilter ℕ) (X : Set ℕ) :=
  insert X (Prod.fst '' {p ∈ P | p.2 ∈ u})

theorem free_on (hx : X.Infinite) :
    ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧ X ∈ u := by
  have h : R0.Centered {X} := by
    intro F sub _ _
    apply hx.mono
    intro x m
    exact mem_iInter₂.mpr fun s hs => (show s = X from sub hs).symm ▸ m
  obtain ⟨p,hp,h⟩ := centered_free_extension h
  exact ⟨p,hp,h _ (mem_singleton _)⟩

theorem infinite_of_free (hu : (u : Filter ℕ) ≤ atTop) {s : Set ℕ} (m : s ∈ u) :
    s.Infinite :=
  Nat.frequently_atTop_iff_infinite.mp
    ((show ∀ᶠ x in (u : Filter ℕ), x ∈ s from m).frequently.filter_mono hu)

theorem System.branch_traces (h : System A P) (hu : (u : Filter ℕ) ≤ atTop)
    (hx : X ∈ u) (ho : X ∈ Orthogonal A) {s} (m : s ∈ branch P u) :
    (traces A s).Infinite := by
  intro f
  have hi : (X ∩ s).Infinite := infinite_of_free hu (inter_mem hx m.2)
  exact orthogonal_positive hi (A := A)
    (fun a ha => (ho a ha).subset fun _ b => ⟨b.1.1,b.2⟩)
    ((h.good s m.1 f).mono inter_subset_right)

theorem System.targets_positive (h : System A P) (hu : (u : Filter ℕ) ≤ atTop)
    (hx : X ∈ u) (ho : X ∈ Orthogonal A) {s t} (ms : s ∈ branch P u)
    (mt : t ∈ targets P u X) : ¬ InIdeal A (t ∩ s) := by
  rcases mem_insert_iff.mp mt with rfl|⟨p,⟨pm,pu⟩,rfl⟩
  · exact orthogonal_positive (infinite_of_free hu (inter_mem hx ms.2))
      (fun a ha => (ho a ha).subset fun _ b => ⟨b.1.1,b.2⟩)
  intro small
  have hi := h.branch_traces hu hx ho (s := s ∩ p.2) ⟨ms.1.yes pm,inter_mem ms.2 pu⟩
  apply hi
  apply (ideal_traces_finite h.ad.2 small).subset
  rintro a ⟨ma,ha⟩
  have hit : (p.1 ∩ a).Infinite := by
    intro fin
    exact ha (((h.tracks.2 a ma _ pm).2 fin).subset fun _ m => ⟨m.1.2,m.2⟩)
  have le := decided h.tracks ma ms.1 (by apply ha.mono; exact fun _ m => ⟨m.1.1,m.2⟩)
  refine ⟨ma,(hit.diff le).mono ?_⟩
  exact fun _ b => ⟨⟨b.1.1,by_contra fun n => b.2 ⟨b.1.2,n⟩⟩,b.1.2⟩

def front (v : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => univ
  | n+1 => front v n ∩ v n

theorem System.follow (h : System A P) (hu : (u : Filter ℕ) ≤ atTop)
    (hx : X ∈ u) (ho : X ∈ Orthogonal A) :
    ∃ a ∈ Orthogonal A, (∀ s ∈ branch P u, AlmostSubset a s) ∧
      ∀ t ∈ targets P u X, (t ∩ a).Infinite := by
  obtain ⟨v,hv⟩ := ((cells_countable h.cp).mono (show branch P u ⊆ {s | Cell P s}
    from fun _ m => m.1)).exists_eq_range ⟨univ,.all,univ_mem⟩
  have ct : (targets P u X).Countable := ((h.cp.mono (show {p ∈ P | p.2 ∈ u} ⊆ P from fun _ a => a.1)).image Prod.fst).insert _
  obtain ⟨w,hw⟩ := ct.exists_eq_range (insert_nonempty _ _)
  obtain ⟨e,he⟩ := h.ca.exists_eq_range h.ad.1.nonempty
  have fc (n) : front v n ∈ branch P u := by
    induction n with
    | zero => exact ⟨.all,univ_mem⟩
    | succ n ih =>
      have hk : v n ∈ branch P u := hv.symm ▸ mem_range_self n
      exact ⟨ih.1.inter hk.1,inter_mem ih.2 hk.2⟩
  let L (n : ℕ) := ⋃ a ∈ e '' Iic n, a
  let Q (n) := front v n \ L n
  have small (n) : InIdeal A (L n) := ⟨_,(finite_Iic n).image e,he.symm ▸
    image_subset_range _ _,AlmostSubset.refl _⟩
  have anti : Antitone Q := by
    apply antitone_nat_of_succ_le
    intro n x m
    refine ⟨m.1.1,fun z => m.2 ?_⟩
    obtain ⟨a,⟨i,l,rfl⟩,ma⟩ := mem_iUnion₂.mp z
    exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem e (show i ∈ Iic (n+1) from
      (show i ≤ n from l).trans (Nat.le_succ _)),ma⟩
  have pos (k n) : (w k ∩ Q n).Infinite := by
    have mk : w k ∈ targets P u X := hw.symm ▸ mem_range_self k
    have out := positive_diff (h.targets_positive hu hx ho (fc n) mk) (small n)
    intro fin
    exact out ((inIdeal_of_finite _ fin).mono fun _ m => ⟨m.1.1,m.1.2,m.2⟩)
  obtain ⟨a,le,hit⟩ := exists_almostSubset_meeting_infinite anti pos
  refine ⟨a,?_,?_,?_⟩
  · intro b m
    rw [he] at m
    obtain ⟨n,rfl⟩ := m
    exact (le n).subset fun _ z => ⟨z.1,fun y => y.2
      (mem_iUnion₂.mpr ⟨_,mem_image_of_mem e (show n ∈ Iic n from mem_Iic.mpr le_rfl),z.2⟩)⟩
  · intro s m
    rw [hv] at m
    obtain ⟨n,rfl⟩ := m
    exact (le (n+1)).trans (almostSubset_of_subset fun _ z => z.1.2)
  intro t m
  rw [hw] at m
  obtain ⟨n,rfl⟩ := m
  exact hit n

theorem System.meet (h : System A P) (hi : X.Infinite) (ho : X ∈ Orthogonal A) :
    ∃ a, (X ∩ a).Infinite ∧ a ∉ A ∧ System (insert a A) P := by
  obtain ⟨u,hu,hx⟩ := free_on hi
  obtain ⟨a,ort,le,hit⟩ := h.follow hu hx ho
  have big := hit X (mem_insert _ _)
  have inf := big.mono inter_subset_right
  have fresh : a ∉ A := fun m => inf (by simpa using ort a m)
  refine ⟨a,big,fresh,⟨h.ad.1.mono (subset_insert _ _),ad_insert_orthogonal h.ad.2 inf ort⟩,
    h.ca.insert _,h.cp,⟨h.tracks.1,?_⟩,h.good.grow (subset_insert _ _)⟩
  intro b mb p pm
  rcases mem_insert_iff.mp mb with eq|mb
  · subst b
    by_cases pick : p.2 ∈ u
    · have yes : Cell P p.2 := by simpa using (Cell.all (P := P)).yes pm
      have m : p.1 ∈ targets P u X := Or.inr ⟨p,⟨pm,pick⟩,rfl⟩
      exact ⟨fun _ => le _ ⟨yes,pick⟩,fun fin => (hit _ m fin).elim⟩
    have no : Cell P p.2ᶜ := by simpa using (Cell.all (P := P)).no pm
    have small : (p.2 ∩ a).Finite :=
      (le p.2ᶜ ⟨no,Ultrafilter.compl_mem_iff_notMem.mpr pick⟩).subset
        fun _ m => ⟨m.2,not_not.mpr m.1⟩
    exact ⟨fun inft => (inft (small.subset (fun _ m => ⟨h.tracks.1 p pm m.1,m.2⟩))).elim,
      fun _ => small⟩
  exact h.tracks.2 b mb p pm

end InfinitaryCombinatorics.MADTheory.PsiRepair
