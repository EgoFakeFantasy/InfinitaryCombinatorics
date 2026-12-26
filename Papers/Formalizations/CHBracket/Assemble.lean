import Formalizations.CHBracket.Link

/-!
# Joining a ground plan and its family of tails
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

def combined (r : M.Star) (z : A M.W) : A M.W :=
  M.weave (r.base.f (M.pre z)) ((r.tail (M.pre z)).f (M.post z))

theorem combined_chart (r : M.Star) : ChartMap (M.combined r) where
  cont := M.weave_cont (r.base.chart.cont.comp M.pre_cont)
    (r.cont.comp (M.pre_cont.prodMk M.post_cont))
  atCut := by
    intro x y j
    rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · simp only [M.same_old,combined,pre_weave,r.base.chart.atCut]
    rw [M.same_new,M.same_new]
    simp only [combined,pre_weave,post_weave,r.base.chart.inj.eq_iff]
    exact and_congr_right fun h => by rw [h,(r.tail _).chart.atCut]
  lip := by
    intro x y j n l e
    rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · simp only [combined,weave_old]
      exact r.base.chart.lip (M.prev_old.mp l) e
    obtain ⟨eq,k⟩ := (M.prev_new (i := i)).mp l
    simp only [combined,weave_new,eq]
    exact (r.tail _).chart.lip k e

def oldValue (i : Stage κ) (a : Chip i) : Chip (M.diag i) :=
  ⟨M.diag a.val,M.diag_le.mpr a.below⟩

def jointPay (r : M.Star) (j : M.W) (ν : OmegaOne) (x : A M.W) : Chip j :=
  if h : j < M.first then
    let e := ((M.before_iff _).mp h).choose_spec
    e ▸ M.oldValue _ (r.base.pay _ ν (M.pre x))
  else (r.tail (M.pre x)).pay ⟨j,le_of_not_gt h⟩ ν (M.post x)

@[simp] theorem joint_early (r : M.Star) (i : Stage κ) (ν x) :
    M.jointPay r (M.diag i) ν x = M.oldValue i (r.base.pay i ν (M.pre x)) := by
  simp only [jointPay,dite_eq_left (M.before i)]
  have aux (j) (h : M.diag j = M.diag i) :
      (h ▸ M.oldValue j (r.base.pay j ν (M.pre x)) : Chip (M.diag i)) =
        M.oldValue i (r.base.pay i ν (M.pre x)) := by
    obtain rfl := M.diag_inj h
    rfl
  exact aux _ _

@[simp] theorem joint_late (r : M.Star) (i : M.Later) (ν x) :
    M.jointPay r i.val ν x = (r.tail (M.pre x)).pay i ν (M.post x) :=
  dite_eq_right (not_lt_of_ge i.property)

theorem assemble (r : M.Star) : ∃ p, M.Link r p := by
  let S := M.diag '' r.base.supp ∪ Subtype.val '' (r.tail default).supp
  let F := slots M.diag '' r.base.dom ∪ slots Subtype.val '' (r.tail default).dom
  have old (i) : M.diag i ∈ S ↔ i ∈ r.base.supp := by
    refine ⟨?_,fun h => .inl (mem_image_of_mem _ h)⟩
    rintro (⟨j,h,e⟩|⟨j,_,e⟩)
    · rwa [← M.diag_inj e]
    exact ((M.earlier i j).ne e.symm).elim
  have later (x) (i : M.Later) : i.val ∈ S ↔ i ∈ (r.tail x).supp := by
    rw [r.supp x default]
    refine ⟨?_,fun h => .inr (mem_image_of_mem _ h)⟩
    rintro (⟨j,_,e⟩|⟨j,h,e⟩)
    · exact ((M.earlier j i).ne e).elim
    rwa [← (show j = i from Subtype.ext e)]
  have oldD (i ν) : (M.diag i,ν) ∈ F ↔ (i,ν) ∈ r.base.dom := by
    refine ⟨?_,fun h => .inl ⟨(i,ν),h,rfl⟩⟩
    rintro (⟨⟨j,μ⟩,h,e⟩|⟨⟨j,μ⟩,_,e⟩)
    · obtain ⟨l,rfl⟩ := Prod.mk.inj e
      rwa [← M.diag_inj l]
    exact ((M.earlier i j).ne (Prod.mk.inj e).1.symm).elim
  have laterD (x) (i : M.Later) (ν) : (i.val,ν) ∈ F ↔ (i,ν) ∈ (r.tail x).dom := by
    rw [r.dom x default]
    refine ⟨?_,fun h => .inr ⟨(i,ν),h,rfl⟩⟩
    rintro (⟨⟨j,μ⟩,_,e⟩|⟨⟨j,μ⟩,h,e⟩)
    · exact ((M.earlier j i).ne (Prod.mk.inj e).1).elim
    obtain ⟨l,rfl⟩ := Prod.mk.inj e
    rwa [← (show j = i from Subtype.ext l)]
  have exists_plan : ∃ p : Iter M.W, p.supp = S ∧ p.f = M.combined r ∧
      p.dom = F ∧ p.pay = M.jointPay r := by
    refine ⟨⟨S,(r.base.small.image _).union ((r.tail _).small.image _),
      fun _ _ => WithTop.coe_lt_top _,_,M.combined_chart r,?_,
      F,(r.base.count.image _).union ((r.tail _).count.image _),?_,M.jointPay r,?_,?_,?_⟩,
      rfl,rfl,rfl,rfl⟩
    · intro j h x
      rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
      · rw [combined,weave_old,r.base.fixed i (mt (old i).mpr h)]
        rfl
      rw [combined,weave_new,(r.tail _).fixed i (mt (later _ i).mpr h)]
      rfl
    · rintro _ (⟨a,h,rfl⟩|⟨a,h,rfl⟩)
      · exact .inl ⟨_,r.base.active a h,rfl⟩
      exact .inr ⟨_,(r.tail _).active a h,rfl⟩
    · intro j ν h x
      rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
      · rw [joint_early,r.base.unused i ν (mt (oldD _ _).mpr h)]
        rfl
      rw [joint_late,(r.tail _).unused i ν (mt (laterD _ _ _).mpr h)]
    · intro j ν x y h
      rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
      · rw [joint_early,joint_early,r.base.early _ _ _ _ (M.same_old.mp h)]
      obtain ⟨eq,k⟩ := (M.same_new (i := i)).mp h
      rw [joint_late,joint_late,eq,(r.tail _).early _ _ _ _ k]
    · intro j ν x
      rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
      · simp only [joint_early]
        exact ((r.base.flat i ν).comp M.pre_cont x).mono fun _ e => congrArg _ e
      simp only [joint_late]
      exact (r.flat _ _).comp (M.pre_cont.prodMk M.post_cont) x
  obtain ⟨p,s,f,d,v⟩ := exists_plan
  refine ⟨p,by rw [s]; exact old,by rw [s]; exact later,by rw [d]; exact oldD,
    by rw [d]; exact laterD,?_,?_,?_⟩
  · simp only [f,combined,pre_weave,post_weave,implies_true]
  · intro i ν x y
    rw [v,joint_early,pre_weave]
    rfl
  intro i ν x y
  rw [v,joint_late,pre_weave,post_weave]

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
