import Formalizations.CHBracket.Fork

/-!
# Agreement and preservation after joining a finite split
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {k : Λ} {n : ℕ} {p : Full D} {S : Finset Λ}

namespace Plan

theorem part_congr {u v : Λ → Word n} (e : ∀ i ∈ S, u i = v i) :
    p.part S u = p.part S v := by
  have eq : tag S u = tag S v := by
    funext x i
    by_cases h : i ∈ S
    · simp [tag,h,e i h]
    simp [tag,h]
  apply Plan.ext
  · rfl
  · exact congrArg (fun g => p.f ∘ g) eq
  · rfl
  funext i ν
  exact congrArg (fun g => p.pay i ν ∘ g) eq

theorem part_split (p : Full D) (h : k ∉ S) (u : Λ → Word n) (b : Word n) :
    (p.part {k} (fun _ => b)).part S u = p.part (insert k S) (Function.update u k b) := by
  have eq : tag {k} (fun _ => b) ∘ tag S u = tag (insert k S) (Function.update u k b) := by
    funext x i
    by_cases e : i = k
    · subst i
      simp [tag,h]
    simp [tag,e]
  apply Plan.ext
  · change p.supp ∪ (↑({k} : Finset Λ) : Set Λ) ∪ ↑S = p.supp ∪ ↑(insert k S)
    ext i
    simp only [mem_union,Finset.mem_coe,Finset.mem_singleton,Finset.mem_insert]
    tauto
  · exact congrArg (fun g => p.f ∘ g) eq
  · rfl
  funext i ν
  exact congrArg (fun g => p.pay i ν ∘ g) eq

theorem part_cut (p : Full D) (k : Λ) (b : Word n) :
    (p.part {k} (fun _ => b)).cut k = p.cut k := by
  have early (i : Λ) (l : (i : WithTop Λ) < k) (x : A Λ) :
      Same i (tag {k} (fun _ => b) x) x := by
    intro j e
    have ne := (e.trans_lt (WithTop.coe_lt_coe.mp l)).ne
    simp [tag,ne]
  apply cut_eq
  · intro i l
    exact ⟨fun h => h.elim id (fun e => ((WithTop.coe_lt_coe.mp l).ne
      (Finset.mem_singleton.mp e)).elim),Or.inl⟩
  · exact fun i l x => p.chart.apply (early i l x)
  · exact fun _ _ _ => Iff.rfl
  exact fun i l ν x => p.early i ν _ _ (early i l x)

theorem splice_pure {q : Plan D k} (l : q ≤ p.cut k) (higher : ∀ i ∈ S, k ≤ i) (m : ℕ) :
    Pure (S,m) p (splice l le_top) := by
  refine ⟨splice_le l le_top,fun x i hi => ?_⟩
  have eq : pull (splice_le l le_top) x = pull l x := p.chart.inj (apply_pull _ _)
  have no : i ∉ q.supp := fun e => (higher i hi).not_gt (WithTop.coe_lt_coe.mp (q.bounded _ e))
  rw [eq,pull_fixed l no]

end Plan

namespace Fork
open Plan
variable (B : Fork p k n) [WellFoundedLT Λ]

theorem join_pure (b : ∀ w, Pure (S,n) (p.part {k} (fun _ => w)) (B.branch w)) :
    Pure (insert k S,n) p B.join := by
  refine ⟨B.join_le,fun x i hi => ?_⟩
  have eq : pull B.join_le x = B.change x :=
    p.chart.inj ((apply_pull _ _).trans (B.from_parent _).symm)
  rw [eq]
  by_cases e : i = k
  · subst i
    exact Agree.of_clip (B.first x).symm
  let w := which k n x
  have hf : B.change x = tag {k} (fun _ => w) (pull (b w).sub x) := by
    apply p.chart.inj
    exact (B.from_parent x).trans (apply_pull (b w).sub x).symm
  rw [hf]
  simp only [tag,Finset.mem_singleton,ite_eq_right e]
  exact (b w).agree x i ((Finset.mem_insert.mp hi).resolve_left e)

theorem join_part (u : Λ → Word n) :
    B.join.part (insert k S) u ≤ (B.branch (u k)).part S u := by
  let w := u k
  have sup : (B.branch w).supp ⊆ B.join.supp := subset_iUnion (fun v => (B.branch v).supp) w
  have dom : (B.branch w).dom ⊆ B.join.dom := subset_iUnion (fun v => (B.branch v).dom) w
  refine ⟨union_subset_union sup (Finset.coe_subset.mpr (Finset.subset_insert _ _)),
    (show (B.branch w).dom ⊆ B.join.dom from dom),fun x => ?_⟩
  let y := tag (insert k S) u x
  have ok : Fits S u y := fun i hi => tag_fits _ _ _ _ (Finset.mem_insert_of_mem hi)
  have eq : which k n y = u k := tag_fits _ _ _ _ (Finset.mem_insert_self _ _)
  refine ⟨untag S n y,?_,?_⟩
  · change (B.branch (u k)).f (tag S u _) = (B.branch (which k n y)).f y
    rw [ok.inverse,eq]
  intro i ν _
  change (B.branch (u k)).pay i ν (tag S u _) = (B.branch (which k n y)).pay i ν y
  rw [ok.inverse,eq]

end Fork

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
