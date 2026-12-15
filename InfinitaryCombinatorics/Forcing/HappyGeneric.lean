import InfinitaryCombinatorics.Forcing.HappyReading

/-!
# Genericity is hereditary for happy families

Mathias, *Happy families*, Corollary 2.5 in the Ramsey-ultrafilter case.
The argument here gives the conclusion for every happy family of positive
reservoirs. It applies to arbitrary Boolean names, including those whose
infinitude and inclusion hold only below a condition.
-/
namespace InfinitaryCombinatorics.Forcing.HappyMathias
open Set SetIdeal

variable {J : SetIdeal ℕ} {D : Set (Condition J)}
variable {B : Type} [CompleteBooleanAlgebra B] {x y : ℕ → B} {b : B}

theorem universal_front (hh : J.Happy) (hd : DenseInOrder D)
    (p : Condition J) :
    ∃ q ≤ p, q.val.stem = p.val.stem ∧ ∀ s ⊆ q.val.stem, Front D s q.val.pool := by
  obtain ⟨u,hu,up,f⟩ := (fronts_dense hh hd p.val.stem.powerset).2 p.property
  let q : Condition J := ⟨⟨p.val.stem,u,up.infinite hh.1,fun i hi j hj =>
    p.val.later i hi j (hu hj)⟩,up⟩
  exact ⟨q,⟨Finset.Subset.refl _,hu,fun _ m n => (n m).elim⟩,rfl,
    fun s hs => f s (Finset.mem_powerset.mpr hs)⟩

/-- If y is generic, all its infinite subsets are generic. This is an
inequality between actual values, so the three antecedents are local. -/
theorem hereditary (hh : J.Happy) (gy : b ≤ genericValue J y)
    (hi : b ≤ infiniteValue x) (sub : b ≤ subsetValue x y) :
    b ≤ genericValue J x := by
  refine le_genericValue.mpr fun D hd => ?_
  let E := {q : Condition J | ∀ s ⊆ q.val.stem, Front D s q.val.pool}
  have he : DenseInOrder E := by
    intro p
    obtain ⟨q,l,_,h⟩ := universal_front hh hd p
    exact ⟨q,l,h⟩
  have meet := le_genericValue.mp gy E he
  apply refine_le
  intro c hc cb
  have h : c ⊓ meets y E ≠ ⊥ := by rwa [inf_eq_left.mpr (cb.trans meet)]
  obtain ⟨q,hq⟩ := positive_inf_join h
  obtain ⟨m,pos⟩ := positive_inf_join hq
  refine ⟨_,pos,inf_le_left,read_subsets m (inf_le_left.trans (cb.trans hi)) ?_⟩
  intro i hn hu
  have no := (le_inside.mp (le_rfl : inside y q.val.stem q.val.pool ≤ _)).2 i hn hu
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  apply bot_unique
  have a := le_subsetValue.mp sub i
  exact (le_inf ((inf_le_inf (inf_le_left.trans cb) le_rfl).trans a)
    (inf_le_left.trans (inf_le_right.trans no))).trans inf_compl_eq_bot.le

/-- The union of stems, in the completion of the induced order. -/
noncomputable def points (J : SetIdeal ℕ) (i : ℕ) : Completion (Condition J) :=
  ⨆ p : Condition J, ⨆ _ : i ∈ p.val.stem, cone p

theorem points_inside (p : Condition J) :
    cone p ≤ inside (points J) p.val.stem p.val.pool := by
  refine le_inside.mpr ⟨fun i h => le_iSup_of_le p (le_iSup_of_le h le_rfl),?_⟩
  intro i hn out
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra pos
  unfold points at pos
  obtain ⟨q,comp⟩ := positive_inf_join pos
  obtain ⟨m,e⟩ := positive_inf_join comp
  obtain ⟨r,l,u⟩ := cone_compat.mp e
  exact out (l.2.2 i (u.1 m) hn)

theorem points_generic (J : SetIdeal ℕ) : genericValue J (points J) = ⊤ := by
  apply top_unique
  refine le_genericValue.mpr fun D hd => ?_
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  apply cone_le_of_dense
  intro q _
  obtain ⟨r,l,m⟩ := hd q
  exact ⟨r,l,(points_inside r).trans (inside_meets m)⟩

theorem generic_infinite (hj : J.Admissible) :
    genericValue J x ≤ infiniteValue x := by
  refine le_iInf fun k => ?_
  let D := {q : Condition J | ∃ n ≥ k, n ∈ q.val.stem}
  have hd : DenseInOrder D := by
    intro p
    obtain ⟨n,m,l⟩ := Mathias.above p.val k
    let q : Condition J := ⟨Mathias.addPoint p.val n m,
      p.property.minus (hj.finite_small (finite_Iic n))⟩
    exact ⟨q,Mathias.addPoint_le m,n,l.le,Finset.mem_insert_self _ _⟩
  refine (le_genericValue.mp (le_rfl : genericValue J x ≤ _) D hd).trans ?_
  refine iSup_le fun q => iSup_le fun hq => ?_
  obtain ⟨n,l,m⟩ := hq
  exact le_iSup_of_le n (le_iSup_of_le l
    ((le_inside.mp (le_rfl : inside x q.val.stem q.val.pool ≤ _)).1 _ m))

theorem generic_avoids (hj : J.Admissible) {a : Set ℕ} (ha : J.Small (· ∈ a)) :
    genericValue J x ≤ finiteOn x a := by
  let D := {q : Condition J | Disjoint q.val.pool a}
  have hd : DenseInOrder D := by
    intro p
    let q : Condition J := ⟨⟨p.val.stem,p.val.pool \ a,
      (p.property.minus ha).infinite hj,
      fun i hi j hj' => p.val.later i hi j hj'.1⟩,p.property.minus ha⟩
    exact ⟨q,⟨Finset.Subset.refl _,fun _ h => h.1,fun _ m n => (n m).elim⟩,
      Set.disjoint_left.mpr fun _ h m => h.2 m⟩
  refine (le_genericValue.mp (le_rfl : genericValue J x ≤ _) D hd).trans ?_
  refine iSup_le fun q => iSup_le fun hq => ?_
  apply le_iSup_of_le (q.val.stem.sup id + 1)
  refine le_iInf fun n => le_iInf fun l => le_iInf fun g => ?_
  have mn : n ∉ q.val.stem := fun m =>
    Nat.not_succ_le_self _ (l.trans (Finset.le_sup (f := id) m))
  exact (le_inside.mp (le_rfl : inside x q.val.stem q.val.pool ≤ _)).2 n mn
    fun nmem => Set.disjoint_left.mp hq nmem g

theorem points_infinite (hj : J.Admissible) : infiniteValue (points J) = ⊤ :=
  top_unique ((points_generic J).ge.trans (generic_infinite hj))

theorem points_avoid (hj : J.Admissible) {a : Set ℕ} (ha : J.Small (· ∈ a)) :
    finiteOn (points J) a = ⊤ :=
  top_unique ((points_generic J).ge.trans (generic_avoids hj ha))

theorem points_hereditary (hh : J.Happy) (x : ℕ → Completion (Condition J)) :
    infiniteValue x ⊓ subsetValue x (points J) ≤ genericValue J x :=
  hereditary hh (le_top.trans (points_generic J).ge) inf_le_left inf_le_right

end InfinitaryCombinatorics.Forcing.HappyMathias
