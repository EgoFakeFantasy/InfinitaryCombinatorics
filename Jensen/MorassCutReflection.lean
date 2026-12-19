import MorassSeedSamples

/-! # Exact reflection of predecessor computations

The test uses only inputs from the smaller hull. It provides the
bounds needed to recognize the projected position and the lower
carriers needed at continuity, and factors through a larger hull.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CutReflection_d / cutReflection_m (ω κ β U B W s X i) in M using I :=
  ⟪∀ r q, Sample_d(ω,κ,U,W,s,X,r,q) →
    ∀ H I, Hull_d(U,B,r,κ,q,q,H) → Hull_d(U,B,r,i,q,q,I) → CutResponse_d(β,X,H,I)⟫

theoremₛ CutReflection_d.guard (h : CutReflection_d (pairs Z) ω κ β U B W s X i)
    (src : Basis Z ω U B W s) (xu : M.MemberSubset X U)
    (iu : M.MemberSubset i U) : SpanGuard_d (pairs Z) ω U B W s κ β X := by
  intro r u q fq qx kq H g
  have qu := sub_comp qx xu
  obtain ⟨I,d⟩ := (src.cut (u.earlier src.ord).1.1).hull iu qu qu
  exact (h _ _ ⟨u,fq,qu,qx,kq⟩ _ _ g d).1

theoremₛ CutReflection_d.controls (h : CutReflection_d (pairs Z) ω κ β U B W s X i)
    (arc : Archive Z ω T A) (loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (sm : SmallLimit_d (pairs Z) ω κ β) (wk : M.mem ω κ) (ik : M.mem i κ)
    (kx : M.mem κ X) (xu : M.MemberSubset X U) (fp : Finite_d (pairs Z) ω p)
    (px : M.MemberSubset p X) : VisibleControls_d (pairs Z) ω A κ β B W s p X := by
  intro e es on' r pred
  have src := (arc.good loc.1).toBasis.cut loc.2.2.2.1.1
  have old := pred.earlier src.ord es
  have ku := sub_comp (sm.2.1.transitive _ sm.1) loc.2.1
  have iu := sub_comp ((sm.2.1.mem sm.1).transitive _ ik) ku
  obtainₛ q, add := ⟪p ∪ {κ}⟫
  have fq := ZF.finite_insert_l (pairs Z) Z arc.hw fp add
  have qx : M.MemberSubset q X := fun z m =>
    ((add z).mp m).elim (px z) (fun eq => eq.symm ▸ kx)
  have qu := sub_comp qx xu
  have kq := (add _).mpr (.inr rfl)
  obtain ⟨H,a⟩ := (src.cut old.1.1).hull ku qu qu
  obtain ⟨I,d⟩ := (src.cut old.1.1).hull iu qu qu
  have vis := (h r q ⟨⟨e,es,on',pred⟩,fq,qu,qx,kq⟩ H I a d).2.2
  obtain ⟨V,vx,m,mx,fm,mv,kv,η,eb,N,D,R,F,l,g,test⟩ :=
    vis.controls arc loc sm wk old fq kq a d.2.1.2.1
  exact ⟨V,vx,m,mx,fm,mv,kv,η,eb,N,D,R,F,l,g,fun z zk f =>
    (test z zk f).shrink (sub_id _) (fun x u => (add x).mpr (.inl u))⟩

theoremₛ CutReflection_d.factor (big : CutReflection_d (pairs Z) ω κ β U B W s Y i)
    (ctx : SeedMap Z ω κ i U B W s Y P j X V D R t k)
    (tr : OrdinalTrace_d j P β δ) (cp : Copies_d j A C)
    (ai : M.MemberSubset a i) :
    CutReflection_d (pairs Z) ω κ β U B W s A a ↔
      CutReflection_d (pairs Z) ω i δ V D R t C a :=
  ctx.checks (L₁ := CutResponse_d β Y) (L₂ := CutResponse_d β A)
    (L₃ := CutResponse_d δ C) cp ai big
    (fun h f g ij jh => h.factor Z ctx.iso ctx.tp tr f g cp ij jh)

theoremₛ CutReflection_d.restrict (h : CutReflection_d (pairs Z) ω κ β U B W s X i)
    (seg : Seg_d W s r) :
    CutReflection_d (pairs Z) ω κ β U B W r X i := by
  rintro v q ⟨⟨e,er,on',p⟩,rest⟩
  have cut : Pred_d W s e v := by
    intro x
    rw [p x]
    exact ⟨fun m => ⟨seg.1 _ m.1,m.2⟩,fun m => ⟨seg.2 e er x m.1 m.2,m.2⟩⟩
  exact h v q ⟨⟨e,seg.1 _ er,on',cut⟩,rest⟩

end InfinitaryCombinatorics.Jensen.Morass
