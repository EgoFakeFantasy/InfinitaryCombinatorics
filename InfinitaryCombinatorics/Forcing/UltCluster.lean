import InfinitaryCombinatorics.Forcing.UltraValues

/-! Cluster points for sequences of names. Work inside a nonzero
Boolean region where infinitely many members are available, extending
their index set to an ultrafilter. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal


namespace BooleanCluster
variable {B : Type} [CompleteBooleanAlgebra B] {D : Set (ℕ → B)}

theorem concentrate {p : B} {v : ℕ → B} (h : p ≤ infiniteValue v) :
    ∃ F : Set (ℕ → B), UltraBase F ∧ ∃ a ∈ F, ∀ n, p ⊓ a n ≤ v n := by
  let t (k n : ℕ) : B := if k ≤ n then pᶜ ⊔ v n else ⊥
  have anti : Antitone t := by
    intro i j ij n
    by_cases jn : j ≤ n
    · simp [t,jn,ij.trans jn]
    simp [t,jn]
  have dir : DirectedInfinite (range t) := by
    refine ⟨range_nonempty _,?_,?_⟩
    · rintro _ ⟨i,rfl⟩ k
      apply top_unique
      let m := max i k
      have pos : p ≤ ⨆ n ≥ k, t i n := (h.trans (iInf_le _ m)).trans
        (iSup_le fun n => iSup_le fun l => le_iSup_of_le n (le_iSup_of_le
          ((le_max_right _ _).trans l) (by simp [t,(le_max_left _ _).trans l])))
      have neg : pᶜ ≤ ⨆ n ≥ k, t i n := le_iSup_of_le m (le_iSup_of_le
        (le_max_right _ _) (by simp [t,m]))
      exact sup_compl_eq_top.symm.le.trans (sup_le pos neg)
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨_,mem_range_self (max i j),anti (le_max_left _ _),anti (le_max_right _ _)⟩
  obtain ⟨F,sub,mx⟩ := extend_directedInfinite dir
  exact ⟨F,ultraBase_of_maximal mx (fun k =>
    ⟨t k,sub (mem_range_self k),fun n hn => if_neg hn.not_ge⟩),
    t 0,sub (mem_range_self _),fun n => by simp [t,inf_sup_left]⟩

noncomputable def limit (D : Set (ℕ → B)) (s : ℕ → B) := ⨆ a ∈ D, subsetValue a s

theorem separated (h : UltraBase D) {s t : ℕ → B} (dis : ∀ n, s n ⊓ t n = ⊥) :
    limit D s ⊓ limit D t = ⊥ := by
  unfold limit
  rw [iSup₂_inf_eq]
  apply iSup_eq_bot.mpr
  intro a
  apply iSup_eq_bot.mpr
  intro ha
  rw [inf_iSup₂_eq]
  refine iSup_eq_bot.mpr fun b => iSup_eq_bot.mpr fun hb => ?_
  obtain ⟨c,hc,ca,cb⟩ := h.1.2.2 _ ha _ hb
  let p := subsetValue a s ⊓ subsetValue b t
  have low (n) : p ⊓ c n ≤ s n := (inf_le_inf inf_le_left (ca n)).trans
    (le_subsetValue.mp le_rfl n)
  have high (n) : p ⊓ c n ≤ t n := (inf_le_inf inf_le_right (cb n)).trans
    (le_subsetValue.mp le_rfl n)
  apply bot_unique
  calc
    p = p ⊓ (⨆ n ≥ 0, c n) := by rw [h.1.2.1 _ hc 0,inf_top_eq]
    _ ≤ ⊥ := by
      rw [inf_iSup₂_eq]
      exact iSup_le fun n => iSup_le fun _ => (le_inf (low n) (high n)).trans_eq (dis n)

/-- The persistent values are disjoint. Fill the region escaping
every ground value by zero. -/
theorem choose_limit (h : UltraBase D) {x : ℕ → ℕ → ℕ → B}
    (hx : ∀ n, PartitionName (x n)) :
    ∃ y, PartitionName y ∧ ∀ k a, limit D (fun n => x n k a) ≤ y k a := by
  let v k a := limit D (fun n => x n k a)
  let f k a := v k a ⊔ (⨆ b, v k b)ᶜ
  have total (k) : (⨆ a, f k a) = ⊤ := by
    apply top_unique
    rw [← sup_compl_eq_top (x := ⨆ a, v k a)]
    exact sup_le (iSup_le fun a => le_iSup_of_le a le_sup_left)
      (le_iSup_of_le 0 le_sup_right)
  choose y l cov dis using fun k => refine_cover _ (total k)
  refine ⟨y,⟨cov,dis⟩,fun k a => ?_⟩
  have eq : v k a = ⨆ b, v k a ⊓ y k b := by rw [← inf_iSup_eq,cov,inf_top_eq]
  refine eq.le.trans (iSup_le fun b => ?_)
  by_cases e : a = b
  · subst b
    exact inf_le_right
  have nz : v k a ⊓ (⨆ b, v k b)ᶜ = ⊥ :=
    bot_unique ((inf_le_inf_right _ (le_iSup (v k) a)).trans inf_compl_eq_bot.le)
  have zero : v k a ⊓ v k b = ⊥ := separated h (fun n => (hx n).2 k a b e)
  refine (inf_le_inf_left _ (l k b)).trans ?_
  unfold f
  rw [inf_sup_left,zero,nz,bot_sup_eq]
  exact bot_le

private theorem avoid (h : UltraBase D) {p : B} (pos : p ≠ ⊥) (s : ℕ → B)
    (miss : p ≤ (limit D s)ᶜ) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ a ∈ D, q ≤ subsetValue a sᶜ := by
  have l : p ≤ ⨆ a ∈ D, subsetValue a s ⊔ subsetValue a sᶜ := le_top.trans (h.2 s).ge
  obtain ⟨a,ha⟩ := compatible_piece pos l
  obtain ⟨mem,nz⟩ := positive_inf_join ha
  have t : subsetValue a s ≤ limit D s := le_iSup_of_le a (le_iSup_of_le mem le_rfl)
  have z : p ⊓ subsetValue a s = ⊥ := bot_unique ((inf_le_inf miss t).trans compl_inf_eq_bot.le)
  rw [inf_sup_left,z,bot_sup_eq] at nz
  exact ⟨_,inf_le_left,nz,a,mem,inf_le_right⟩

theorem simultaneous {X : Type} (h : UltraBase D) {p : B} (pos : p ≠ ⊥)
    {v : ℕ → B} (base : ∃ a ∈ D, ∀ n, p ⊓ a n ≤ v n)
    (s : X → ℕ → B) (T : Finset X) (miss : ∀ x ∈ T, p ≤ (limit D (s x))ᶜ)
    (k : ℕ) : ∃ n ≥ k, ∃ q ≤ p, q ≠ ⊥ ∧ q ≤ v n ∧ ∀ x ∈ T, q ≤ (s x n)ᶜ := by
  classical
  have aux : ∃ q ≤ p, q ≠ ⊥ ∧ ∃ a ∈ D, ∀ n, q ⊓ a n ≤ v n ∧
      ∀ x ∈ T, q ⊓ a n ≤ (s x n)ᶜ := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨a,m,l⟩ := base
      exact ⟨p,le_rfl,pos,a,m,fun n => ⟨l n,by simp⟩⟩
    | @insert x T _ ih =>
      obtain ⟨q,l,nz,a,ha,w⟩ := ih (fun y u => miss y (Finset.mem_insert_of_mem u))
      obtain ⟨r,rq,hr,b,hb,rb⟩ := avoid h nz (s x)
        (l.trans (miss x (Finset.mem_insert_self _ _)))
      obtain ⟨c,hc,ca,cb⟩ := h.1.2.2 _ ha _ hb
      refine ⟨r,rq.trans l,hr,c,hc,fun n =>
        ⟨(inf_le_inf rq (ca n)).trans (w n).1,fun y hy => ?_⟩⟩
      rcases Finset.mem_insert.mp hy with rfl | old
      · exact (inf_le_inf_left _ (cb n)).trans (le_subsetValue.mp rb n)
      exact (inf_le_inf rq (ca n)).trans ((w n).2 y old)
  obtain ⟨q,l,nz,a,ha,w⟩ := aux
  obtain ⟨n,t⟩ := compatible_piece nz (le_top.trans (h.1.2.1 _ ha k).ge)
  obtain ⟨kn,t⟩ := positive_inf_join t
  exact ⟨n,kn,_,inf_le_left.trans l,t,w n⟩

end BooleanCluster
end InfinitaryCombinatorics.Forcing
