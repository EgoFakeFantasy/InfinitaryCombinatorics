import Formalizations.MeetingMAD.FiniteDetectorBase

namespace Formalizations.MeetingMAD

open Set

def pullGraph (f : ℕ → Finset ℕ → ℕ) (W : Set ℕ) : Bank (Finset ℕ) :=
  fun n => {e | f n e ∈ W}

/-- Distinct nonempty physical packets have disjoint target images.
No injectivity within a packet is assumed. -/
def TargetSeparated (r : ℕ) (V : VertexBank) (f : ℕ → Finset ℕ → ℕ) : Prop :=
  ∀ n m, n ≠ m → (V n).Nonempty → (V m).Nonempty →
    ∀ e ∈ edgeDomain r (V n), ∀ e' ∈ edgeDomain r (V m), f n e ≠ f m e'

theorem TargetSeparated.restrict {r : ℕ} {V U : VertexBank} {f}
    (h : TargetSeparated r V f) (hU : Subbank U V) : TargetSeparated r U f := by
  intro n m hnm hn hm e he e' he'
  exact h n m hnm (hn.mono (hU n)) (hm.mono (hU m))
    e (edgeDomain_mono (hU n) he) e' (edgeDomain_mono (hU m) he')

def DetectorConclusion (F : Set (Set ℕ)) (r : ℕ) : Prop :=
  ∀ V : VertexBank, Growing V → ∀ f : ℕ → Finset ℕ → ℕ, TargetSeparated r V f →
    ∃ W ∈ F, Positive (fun n => cliqueRank r (V n)) (pullGraph f W)

/-- Arity zero is the one target-value selector step. Along a growing
subsequence, the target values are genuinely distinct. -/
theorem detector_zero {F Spl : Set (Set ℕ)} (h : DetectorTables F Spl) :
    DetectorConclusion F 0 := by
  classical
  intro V hg f hsep
  choose row hrow hbig using hg
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun j v => row (j+1) (v+1))
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => idx i+1
  have hidx (j : ℕ) : idx j = row j (arg j) := by cases j <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    rw [hidx (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow _ _))
  have hV (j : ℕ) : j < (V (idx j)).card := by rw [hidx]; exact hbig _ _
  let t := fun j => f (idx j) ∅
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra hn
    exact hsep (idx i) (idx j) (fun he => hn (hstrict.injective he))
      (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hV i)))
      (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hV j)))
      ∅ ⟨Finset.empty_subset _,Finset.card_empty⟩
      ∅ ⟨Finset.empty_subset _,Finset.card_empty⟩ hij
  obtain ⟨W,hW,hHit⟩ := h.baseHit (Set.range t) (Set.infinite_range_of_injective hinj)
  have hIndices : {j | t j ∈ W}.Infinite := by
    intro hFin
    apply hHit
    exact (hFin.image t).subset (by
      rintro x ⟨⟨j,rfl⟩,hx⟩
      exact ⟨j,hx,rfl⟩)
  refine ⟨W,hW,fun K N => ?_⟩
  obtain ⟨j,hj,hlarge⟩ := exists_nat_gt_of_infinite hIndices (max K N)
  have hcl : Clique 0 (pullGraph f W (idx j)) (V (idx j)) := by
    intro e he hec
    have he' := Finset.card_eq_zero.mp hec
    subst e
    exact hj
  exact ⟨idx j,le_trans (show N ≤ j by omega) (hstrict.id_le j),
    lt_of_lt_of_le (lt_trans (show K < j by omega) (hV j))
      (card_le_cliqueRank (Finset.Subset.refl _) hcl)⟩

/-- For any arity (including zero), a positive graph contains growing
actual clique witnesses on every retained nonempty row. -/
theorem growing_witness_cond {r : ℕ} {V : VertexBank} {H : Bank (Finset ℕ)}
    (h : Positive (fun n => cliqueRank r (V n)) H) :
    ∃ U, Subbank U V ∧ Growing U ∧ ∀ n, (U n).Nonempty → Clique r (H n) (U n) := by
  classical
  have hex (n : ℕ) : ∃ X ⊆ V n, X.card = cliqueRank r (V n) (H n) ∧
      ((X.Nonempty) → Clique r (H n) X) := by
    by_cases hz : cliqueRank r (V n) (H n) = 0
    · exact ⟨∅,Finset.empty_subset _,by simp [hz],by simp⟩
    · obtain ⟨X,hX,hcl,hcard⟩ := exists_cliqueRank_witness (Nat.pos_of_ne_zero hz)
      exact ⟨X,hX,hcard,fun _ => hcl⟩
  choose U hU hCard hcl using hex
  exact ⟨U,hU,fun K N => by
    obtain ⟨n,hn,hbig⟩ := h K N
    exact ⟨n,hn,by rw [hCard]; exact hbig⟩,hcl⟩

/-- At one actual forward-link step apply the strictly lower-arity
detector to a full growing bank of link coordinates. -/
theorem detector_link_step {F : Set (Set ℕ)} {r : ℕ}
    (ih : DetectorConclusion F r) {V : VertexBank} (hg : Growing V)
    {f : ℕ → Finset ℕ → ℕ} (hsep : TargetSeparated (r+1) V f) :
    ∃ U, Subbank U V ∧ Growing U ∧ ∃ a : ℕ → ℕ, ∃ W ∈ F,
      ∀ n, (U n).Nonempty →
        a n ∈ V n ∧ U n ⊆ forwardPool (V n) (a n) ∧
        Clique r {e | f n (insert (a n) e) ∈ W} (U n) := by
  obtain ⟨a,ha,hgA⟩ := growing_forward V hg
  let A : VertexBank := fun n => forwardPool (V n) (a n)
  let f' : ℕ → Finset ℕ → ℕ := fun n e => f n (insert (a n) e)
  have hsep' : TargetSeparated r A f' := by
    intro n m hnm hn hm e he e' he'
    have hnV : (V n).Nonempty := hn.mono (forwardPool_subset _ _)
    have hmV : (V m).Nonempty := hm.mono (forwardPool_subset _ _)
    have hvalid (j : ℕ) (hj : (V j).Nonempty) (E : Finset ℕ) (hE : E ∈ edgeDomain r (A j)) :
        insert (a j) E ∈ edgeDomain (r+1) (V j) := by
      have hnot : a j ∉ E := fun hh => not_mem_forwardPool _ _ (hE.1 hh)
      exact ⟨Finset.insert_subset (ha j hj) (hE.1.trans (forwardPool_subset _ _)),
        by rw [Finset.card_insert_of_notMem hnot,hE.2]⟩
    exact hsep n m hnm hnV hmV _ (hvalid n hnV e he) _ (hvalid m hmV e' he')
  obtain ⟨W,hW,hpos⟩ := ih A hgA f' hsep'
  obtain ⟨U,hU,hgU,hcl⟩ := growing_witness_cond hpos
  exact ⟨U,fun n => (hU n).trans (forwardPool_subset _ _),hgU,a,W,hW,
    fun n hn => ⟨ha n (hn.mono ((hU n).trans (forwardPool_subset _ _))),
      hU n,hcl n hn⟩⟩

noncomputable def leastVertex (e : Finset ℕ) : ℕ :=
  if h : e.Nonempty then e.min' h else 0

theorem leastVertex_mem {e : Finset ℕ} (h : e.Nonempty) : leastVertex e ∈ e := by
  simp [leastVertex,h,Finset.min'_mem]

theorem leastVertex_le {e : Finset ℕ} {x : ℕ} (hx : x ∈ e) : leastVertex e ≤ x := by
  have h : e.Nonempty := ⟨x,hx⟩
  simpa [leastVertex,h] using Finset.min'_le e x hx

/-- The countable preparation produces actual centers in each late
physical packet. All edges are already supported by the guard at their
first center, before the final finite-color diagonal is performed. -/
structure CenterPreparation (r : ℕ) (V : VertexBank) (f : ℕ → Finset ℕ → ℕ)
    (F : Set (Set ℕ)) where
  rows : ℕ → ℕ
  row_strict : StrictMono rows
  center : ℕ → ℕ → ℕ
  guard : ℕ → Set ℕ
  guard_mem : ∀ i, guard i ∈ F
  center_mem : ∀ n i, i < n → center n i ∈ V (rows n)
  center_strict : ∀ n i j, i < j → j < n → center n i < center n j
  edge_property : ∀ (n : ℕ) (t : Finset ℕ), t.card = r+1 → (∀ i ∈ t, i < n) →
    f (rows n) (t.image (center n)) ∈ guard (leastVertex t)

/-- Build literal nested forward-link packets and choose a diagonal row
on which all earlier centers are actually defined. -/
theorem prepare_centers {F : Set (Set ℕ)} {r : ℕ} (ih : DetectorConclusion F r)
    {V : VertexBank} (hg : Growing V) {f : ℕ → Finset ℕ → ℕ}
    (hsep : TargetSeparated (r+1) V f) : Nonempty (CenterPreparation r V f F) := by
  classical
  let State := {U : VertexBank // Subbank U V ∧ Growing U}
  have step (U : State) :
      ∃ T : State, Subbank T.val U.val ∧ ∃ a : ℕ → ℕ, ∃ W ∈ F,
        ∀ n, (T.val n).Nonempty →
          a n ∈ U.val n ∧ T.val n ⊆ forwardPool (U.val n) (a n) ∧
          Clique r {e | f n (insert (a n) e) ∈ W} (T.val n) := by
    obtain ⟨T,hT,hgT,a,W,hW,hinc⟩ :=
      detector_link_step ih U.property.2 (hsep.restrict U.property.1)
    exact ⟨⟨T,fun n => (hT n).trans (U.property.1 n),hgT⟩,hT,a,W,hW,hinc⟩
  choose next hnext a W hW hinc using step
  let chain : ℕ → State := Nat.rec ⟨V,fun _ => Finset.Subset.refl _,hg⟩ (fun _ U => next U)
  let U : ℕ → VertexBank := fun i => (chain i).val
  have hanti : Antitone U := antitone_nat_of_succ_le (fun i => hnext (chain i))
  choose row hrow hbig using (fun i N => (chain i).property.2 i N)
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun i n => row (i+1) (n+1))
  let arg : ℕ → ℕ := fun i => match i with
    | 0 => 0
    | j+1 => idx j+1
  have hidx (i : ℕ) : idx i = row i (arg i) := by cases i <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun i => by
    rw [hidx (i+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow _ _))
  have hU (n : ℕ) : (U n (idx n)).Nonempty := Finset.card_pos.mp (by
    rw [hidx]
    exact lt_of_le_of_lt (Nat.zero_le _) (hbig _ _))
  let center (n i : ℕ) := a (chain i) (idx n)
  let guard (i : ℕ) := W (chain i)
  have hinc' (n i : ℕ) (hi : i < n) :
      center n i ∈ U i (idx n) ∧
        U (i+1) (idx n) ⊆ forwardPool (U i (idx n)) (center n i) ∧
        Clique r {e | f (idx n) (insert (center n i) e) ∈ guard i} (U (i+1) (idx n)) :=
    hinc (chain i) _ ((hU n).mono (hanti (Nat.succ_le_of_lt hi) _))
  have hcm (n i : ℕ) (hi : i < n) : center n i ∈ V (idx n) :=
    (chain i).property.1 _ (hinc' n i hi).1
  have hcs (n i j : ℕ) (hij : i < j) (hj : j < n) : center n i < center n j :=
    (Finset.mem_filter.mp ((hinc' n i (hij.trans hj)).2.1
      (hanti (Nat.succ_le_of_lt hij) _ (hinc' n j hj).1))).2
  refine ⟨⟨idx,hstrict,center,guard,fun i => hW (chain i),hcm,hcs,?_⟩⟩
  intro n t ht htn
  have htne : t.Nonempty := Finset.card_pos.mp (by omega)
  let i := leastVertex t
  have hi : i ∈ t := leastVertex_mem htne
  let e := (t.erase i).image (center n)
  have heSub : e ⊆ U (i+1) (idx n) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hjt := Finset.mem_of_mem_erase hj
    have hij : i < j := lt_of_le_of_ne (leastVertex_le hjt) (Finset.ne_of_mem_erase hj).symm
    exact hanti (Nat.succ_le_of_lt hij) _ (hinc' n j (htn j hjt)).1
  have heCard : e.card = r := by
    have hinj : Set.InjOn (center n) (↑(t.erase i) : Set ℕ) := by
      intro j hj l hl heq
      have hjn := htn j (Finset.mem_of_mem_erase hj)
      have hln := htn l (Finset.mem_of_mem_erase hl)
      rcases lt_trichotomy j l with h | h | h
      · exact ((hcs n j l h hln).ne heq).elim
      · exact h
      · exact ((hcs n l j h hjn).ne heq.symm).elim
    change ((t.erase i).image (center n)).card = r
    rw [Finset.card_image_of_injOn hinj]
    have := Finset.card_erase_add_one hi
    omega
  have hEdge := (hinc' n i (htn i hi)).2.2 e heSub heCard
  have heq : insert (center n i) e = t.image (center n) := by
    change insert (center n i) ((t.erase i).image (center n)) = _
    rw [← Finset.image_insert,Finset.insert_erase hi]
  change f (idx n) (insert (center n i) e) ∈ guard i at hEdge
  rwa [heq] at hEdge

end Formalizations.MeetingMAD