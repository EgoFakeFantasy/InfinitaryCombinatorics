import CondenseLocal

/-! # Condensation for every level

Reduce a bounded trace to an earlier level. For an unbounded trace,
collapse the extensional hull and identify its range by local
condensation. The induction on heights is carried out inside the model
by separating the counterexamples and taking a least one. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

theoremₛ limit_condenses (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L)
    (ih : PriorCollapse Z ω γ) (rows : LimitRows Z ω γ U L) :
    Condenses_d (pairs Z) ω γ U L := by
  classical
  intro X xu f
  by_cases b : ∃ δ V N, M.mem δ γ ∧ Layer_d (pairs Z) ω δ V N ∧ M.MemberSubset X V
  · obtain ⟨_,_,_,d,v,xv⟩ := b
    exact collapse_bounded hw l ih f d v xv
  have a : AtLimit Z ω γ U L X :=
    ⟨hw,l,rows,ih,xu,f,fun {_ _ _} d v t => b ⟨_,_,_,d,v,t⟩⟩
  obtain ⟨T,j,tr,iso,_⟩ := mc_collapse_l (ZF.models_kpi_l Z) a.ext
  have h : LimitMap Z ω γ U L X T j := ⟨a,tr,iso⟩
  obtain ⟨ξ,S,u,r⟩ := h.range
  exact ⟨ξ,T,S,j,u,r,iso,h.order r,fun _ _ e => h.pull e,fun _ _ cp => h.floors cp⟩

theoremₛ Layer_d.condenses (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) :
    Condenses_d (pairs Z) ω γ U L := by
  let I := pairs Z
  have K := ZF.modelsKP Z
  have wo := hw.isOrdinal K
  obtain ⟨δ,o,s⟩ := KP.ordinal_successor_l K l.ord
  obtainₛ D, read := ⟪a ∈ δ | ∃ V N, Layer_d(ω,a,V,N) ∧ ¬ Condenses_d(ω,a,V,N)⟫ using I
  apply Classical.byContradiction
  intro n
  obtain ⟨α,ad,min⟩ := KP.mem_minimal_exists_d K
    ⟨γ,(read _).mpr ⟨s.predecessor_mem,U,L,l,n⟩⟩
  obtain ⟨a,V,N,v,bad⟩ := (read α).mp ad
  have p : PriorCollapse Z ω α := by
    intro ξ X R t x
    exact Classical.byContradiction fun u => min ξ
      ((read _).mpr ⟨o.transitive _ a _ t,X,R,x,u⟩) t
  apply bad
  rcases v.cases wo with rfl|⟨ξ,X,R,t,b,_,g,k⟩|⟨w,m⟩
  · exact first_condenses v
  · exact successor_condenses hw v p t b g k
  exact limit_condenses hw v p (v.limit wo w m)

theoremₛ Archive.collapse (a : Archive Z ω T A) (g : Level_d A U L B W E)
    (seg : Seg_d W E s) (xu : M.MemberSubset X U) (b : Shut_d B X) (c : Shut_d s X) :
    ∃ V N D R F t j, Level_d A V N D R F ∧ (V = U ∨ M.mem V U) ∧ Seg_d R F t ∧
      Reduct X V j L B W s N D R t := by
  obtain ⟨_,⟨γ,l⟩,base,w,e⟩ := a.read.mp g
  have hw := a.hw
  have f := base.closed hw l xu b
  obtain ⟨δ,V,N,j,d,v,k⟩ := l.condenses hw X xu f
  have vu : V = U ∨ M.mem V U := by
    rcases v.compare l hw with r|r|r
    · exact .inl r.2.1
    · exact .inr r.2
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) γ (d _ r.1)).elim
  obtain ⟨D,R,F,r⟩ := a.earlier g v vu
  obtain ⟨_,_,dst,ord,jobs⟩ := a.read.mp r
  have route : Route Z ω U L X V N j E W F R :=
    ⟨k.chart hw l v xu f,e,jobs,w,ord⟩
  obtain ⟨t,cut,pair⟩ := route.sync seg c
  refine ⟨V,N,D,R,F,t,j,r,vu,cut,pair,?_,k.2.1,k.2.2.1⟩
  intro Y S cp
  have t := k.2.2.2 Y S cp
  exact ⟨fun h => (t.mp (base.closed hw l (sub_comp (cp.left k.1) xu) h)).shut dst,
    fun h => (t.mpr (dst.closed hw v (cp.right k.1) h)).shut base⟩

theoremₛ Archive.hierarchy (a : Archive Z ω T A) : Hierarchy Z ω A :=
  ⟨a.good,a.unique,a.cmp,a.down,a.bottom,a.collapse⟩

theoremₛ cofinal_levels (Z : M.Models ZF) (hw : M.IsOmega ω)
    (all : ∀ x : M.Domain, L_d x) : CofinalLevels Z ω := by
  intro K
  obtain ⟨_,U,L,l,ku⟩ := layers_cofinal Z hw all K
  obtain ⟨A,a⟩ := archive_ex l hw
  obtain ⟨B,W,E,r⟩ := a.row l (.inl rfl)
  have e := (a.read.mp r).2.2.2.2
  exact ⟨A,U,L,B,W,E,a.hierarchy,r,ku,e.reads hw (l.tr hw) (l.well hw)⟩

end InfinitaryCombinatorics.Jensen.Fine
