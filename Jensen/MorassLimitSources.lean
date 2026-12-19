import MorassSegmentSystem

/-! # Restricting the source rows to nonzero limits

Intersect the club for each terminal label with the club of closure
points of the identity. Do this before taking the largest viable set
of marks so its predecessor quantifiers use the restricted family.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ OrdinalFamily_d.limit_rows (fam : OrdinalFamily_d κ θ Q) (base : Base Z ω κ) :
    ∃ P, OrdinalFamily_d κ θ P ∧
      ∀ i F, Rd_entry_d i F P → Rd_entry_d i F Q ∧ M.IsLimitOrdinal i := by
  obtainₛ P, cut := ⟪z ∈ Q | ∃ i F, kpair_sat_l(z,i,F) ∧ Formula.satisfies_isLimitOrdinal_iff(i)⟫
  have read i F : Rd_entry_d i F P ↔ Rd_entry_d i F Q ∧ M.IsLimitOrdinal i := by
    constructor
    · rintro ⟨z,k,m⟩
      obtain ⟨n,_,_,q,e⟩ := (cut _).mp m
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M k q
      exact ⟨⟨z,k,n⟩,e⟩
    rintro ⟨⟨z,k,m⟩,h⟩
    exact ⟨z,k,(cut _).mpr ⟨m,i,F,k,h⟩⟩
  refine ⟨P,⟨?_,?_,?_⟩,fun _ _ => (read _ _).mp⟩
  · obtain ⟨f,inj⟩ := ZF.exists_inclusionInjection Z (pairs Z) (sub_id κ)
    obtain ⟨C,c,lim⟩ := oc_fn_club_l (pairs Z) Z base.hw base.wk base.reg
      (fn0_of_function_l (ZF.modelsKP Z) inj.1)
    intro t mt
    obtain ⟨A,a,m⟩ := fam.1 t mt
    obtain ⟨D,d,inter⟩ := oc_inter_club_l (pairs Z) Z base.hw base.wk base.reg a c
    refine ⟨D,d,?_⟩
    intro i h
    obtain ⟨ia,ic⟩ := (inter _).mp h
    obtain ⟨F,q,e⟩ := m _ ia
    exact ⟨F,(read _ _).mpr ⟨q,((lim i).mp ic).2.1⟩,e⟩
  · intro t mt s st
    obtain ⟨l,lk,h⟩ := fam.2.1 _ mt _ st
    exact ⟨l,lk,fun i F li m => h i F li ((read _ _).mp m).1⟩
  intro i F m
  obtain ⟨ik,t,mt,u,uk,a,e,fix,crit,h⟩ := fam.2.2 _ _ ((read _ _).mp m).1
  exact ⟨ik,t,mt,u,uk,a,e,fix,crit,fun j H y ij n => h j H y ij ((read _ _).mp n).1⟩

set_predicate LimitSources_d / limitSources_m (D) in M :=
  ⟪∀ i x, rd_entry0_sat_l(i,x,D) → Formula.satisfies_isLimitOrdinal_iff(i)⟫

theoremₛ limit_segments (H : M.Models ZFL) (base : Base (lZF H) ω κ)
    (ht : M.IsHartogsNumber (pairs (lZF H)) θ κ) :
    ∃ D R, SegmentSystem_d (pairs (lZF H)) ω κ θ D R ∧ LimitSources_d D := by
  let Z := lZF H
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  have rows := (canonicalCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (canonicalCharts_models H) (fun _ => κ))
  obtain ⟨Q,q,_,read,_,_,_,b⟩ := rows ω κ θ base.hw base.wk base.reg ht
  obtain ⟨P,p,sub⟩ := q.limit_rows base
  obtain ⟨D,d⟩ := max_marks Z base.ord p ω
  obtain ⟨R,r⟩ := keep_charts Z D P
  have ctx : Marking Z ω κ θ P D :=
    ⟨base,ht.1,p,fun i F m => read i F (sub _ _ m).1,d⟩
  refine ⟨D,R,ctx.system r ?_,?_⟩
  · intro i ik
    obtain ⟨u,uk,h⟩ := b _ ik
    exact ⟨u,uk,fun F m => h _ (sub _ _ m).1⟩
  intro i x m
  obtain ⟨_,_,a,_⟩ := (d.viable _ _ m).1
  exact (sub _ _ a).2

end InfinitaryCombinatorics.Jensen.Morass
