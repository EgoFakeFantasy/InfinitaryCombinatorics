import InfinitaryCombinatorics.Forcing.PredictorCountable
import InfinitaryCombinatorics.Forcing.CohenBounds

/-! A predictor may choose its own infinite set of active positions.
Outside the support of both that set and the prediction table, a Cohen
row can defeat the table after deciding its entire strict prefix. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

variable {I : Type}

private theorem fill (p : Poset (I × ℕ)) (i : I) (n : ℕ) :
    ∃ r ≤ p, ∀ j < n, ∃ a, ((i,j),a) ∈ graph r := by
  induction n with
  | zero => exact ⟨p,le_rfl,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨r,rp,ok⟩ := ih
    obtain ⟨u,ur,hu⟩ : ∃ u ≤ r, (i,n) ∈ support u := by
      by_cases h : (i,n) ∈ support r
      · exact ⟨r,le_rfl,h⟩
      obtain ⟨u,ur,hu⟩ := add h 0
      exact ⟨u,ur,mem_support.mpr ⟨_,hu⟩⟩
    refine ⟨u,ur.trans rp,fun j l => ?_⟩
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl | lt
    · exact mem_support.mp hu
    obtain ⟨a,h⟩ := ok _ lt
    exact ⟨a,stronger.mp ur h⟩

/-- Retain both initial requirements and the decided prefix, but erase
any accidental decision of the digit at n. -/
theorem prefix_free {p q : Poset (I × ℕ)} {i : I} {n : ℕ} (c : Compatible p q)
    (hp : (i,n) ∉ support p) (hq : (i,n) ∉ support q) :
    ∃ r ≤ p, r ≤ q ∧ (i,n) ∉ support r ∧
      ∃ s : Fin n → ℕ, cone r ≤ prefixValue (row i) s := by
  classical
  obtain ⟨t,tp,tq⟩ := c
  obtain ⟨u,ut,h⟩ := fill t i n
  let G := (graph u).filter (fun z => z.1 ≠ (i,n))
  have ok : Functional G := fun j a b ha hb =>
    assigns u j a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
  let r : Poset (I × ℕ) := OrderDual.toDual ⟨G,ok⟩
  have sub {v} (l : t ≤ v) (fresh : (i,n) ∉ support v) : r ≤ v := by
    apply stronger.mpr
    rintro ⟨j,a⟩ ha
    refine Finset.mem_filter.mpr ⟨stronger.mp (ut.trans l) ha,?_⟩
    exact fun e => fresh (e ▸ mem_support.mpr ⟨a,ha⟩)
  refine ⟨r,sub tp hp,sub tq hq,?_,?_⟩
  · intro bad
    obtain ⟨a,ha⟩ := mem_support.mp bad
    exact (Finset.mem_filter.mp (show ((i,n),a) ∈ G from ha)).2 rfl
  choose s hs using fun j : Fin n => h j j.isLt
  refine ⟨s,le_iInf fun j => decides (p := r) ?_⟩
  exact Finset.mem_filter.mpr ⟨hs j,fun e => j.isLt.ne (congrArg Prod.snd e)⟩

theorem few_predicted {v : PredictorCode (Algebra I)} (hv : PredictorName v) :
    {i | predictsValue (row i) v ≠ ⊥}.Countable := by
  obtain ⟨S,cs,dom⟩ := countable_support v.1
  obtain ⟨T,ct,table⟩ := countable_support
    (fun z : Σ n, (Fin n → ℕ) × ℕ => v.2 z.1 z.2.1 z.2.2)
  apply ((cs.union ct).image Prod.fst).mono
  intro i hi
  by_contra out
  apply hi
  refine iSup_eq_bot.mpr fun k => cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨n,pos,kn,new⟩ := fresh_tail p i (hv.1.possiblePoints (cone_pos p)) k
  have fresh : (i,n) ∉ S ∪ T := fun h => out (mem_image_of_mem Prod.fst h)
  obtain ⟨q,sub,dec,cmp⟩ := dom n p pos
  obtain ⟨r,rp,rq,unused,s,pre⟩ := prefix_free cmp new
    (fun h => fresh (Or.inl (sub h)))
  obtain ⟨a,ha⟩ := (hv.2 n).possible (cone_pos r) s
  obtain ⟨u,ur,hit,miss⟩ := (table ⟨n,s,a⟩).fresh ha
    (fun h => fresh (Or.inr h)) unused (a+1)
  have act : cone u ≤ v.1 n := (cone_mono (ur.trans rq)).trans dec
  have neg : cone u ≤ (v.2 n s (a+1))ᶜ :=
    le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (bot_unique
      ((inf_le_inf_right _ hit).trans ((hv.2 n).2 s a _ (Nat.lt_succ_self a).ne).le)))
  have bad : cone u ≤ v.1 n ⊓ prefixValue (row i) s ⊓ row i n (a+1) ⊓ (v.2 n s (a+1))ᶜ :=
    le_inf (le_inf (le_inf act ((cone_mono ur).trans pre)) miss) neg
  have good := (cone_mono (ur.trans rp)).trans (l.trans ((iInf_le _ n).trans
    ((iInf_le _ kn).trans ((iInf_le _ s).trans (iInf_le _ (a+1))))))
  exact cone_pos u (bot_unique ((le_inf bad good).trans inf_compl_eq_bot.le))

theorem prediction_values (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PredictorName (predictsValue (B := Algebra I)) ℵ₁ ∧
    DominatingValue PartitionName PredictorName (predictsValue (B := Algebra I)) #I := by
  obtain ⟨S,size,escape⟩ := one_outside big
  have upper : ∃ F : Set (ℕ → ℕ → Algebra I), #F ≤ ℵ₁ ∧ (∀ x ∈ F, PartitionName x) ∧
      ∀ p, PredictorName p → (⨅ x ∈ F, predictsValue x p) = ⊥ := by
    refine ⟨row '' S,mk_image_le.trans size,?_,?_⟩
    · rintro _ ⟨i,_,rfl⟩
      exact row_name i
    intro p hp
    obtain ⟨i,hi,out⟩ := escape _ (few_predicted hp)
    exact bot_unique ((iInf_le_of_le (row i) (iInf_le _ (mem_image_of_mem _ hi))).trans_eq
      (Classical.byContradiction out))
  refine ⟨⟨upper,fun _ small => Predictors.small small⟩,?_,?_⟩
  · let X := {x : ℕ → ℕ → Algebra I | PartitionName x}
    choose p valid full using fun x : X => PredictorName.of_real x.property
    refine ⟨range p,mk_range_le.trans (continuum big pow).2,forall_mem_range.mpr valid,
      fun x hx => ?_⟩
    let i : X := ⟨x,hx⟩
    exact top_unique (le_iSup_of_le (p i)
      (le_iSup_of_le (mem_range_self i) (full i).ge))
  intro J small p hp
  obtain ⟨i,hi⟩ := outside big small _ (fun j => few_predicted (hp j))
  exact ⟨_,row_name i,fun j => Classical.byContradiction (hi j)⟩

end Cohen


end InfinitaryCombinatorics.Forcing
