import MorassSmallBarrier

/-! # From a cofinal trace to coverage

Above a missing ordinal the next visible ordinal must be a limit.
Consequently a cofinal trace always sees enough limit layers to
recover single injections, even without a shared table.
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

theoremₛ SmallLimit_d.limit (sm : SmallLimit_d (pairs Z) ω κ β) : M.IsLimitOrdinal β := by
  refine ⟨sm.2.1,⟨κ,sm.1⟩,?_⟩
  intro z zb
  obtain ⟨a,ab,za,_⟩ := sm.2.2 _ zb
  exact ⟨a,ab,za⟩

theoremₛ SmallLimit_d.visible (sm : SmallLimit_d (pairs Z) ω κ β)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω τ U L)
    (cl : Floor_d (pairs Z) ω U X) (xu : M.MemberSubset X U)
    (co : CofinalTrace_d β X) (wk : M.mem ω κ) (zb : M.mem z β) :
    ∃ γ, M.mem γ β ∧ M.mem γ X ∧ M.mem z γ ∧ M.IsLimitOrdinal γ := by
  classical
  obtain ⟨a,ab,za,ka,lim,_⟩ := sm.2.2 _ zb
  by_cases ax : M.mem a X
  · exact ⟨a,ab,ax,za,lim⟩
  obtainₛ P, read := ⟪t ∈ β | t ∈ X ∧ a ∈ t⟫
  obtain ⟨t,tb,tx,at'⟩ := co _ ab
  obtain ⟨γ,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨t,(read _).mpr ⟨tb,tx,at'⟩⟩
  obtain ⟨gb,gx,ag⟩ := (read _).mp m
  have go := sm.2.1.mem gb
  refine ⟨γ,gb,gx,go.transitive _ ag _ za,?_⟩
  rcases ordinal_step Z go ⟨a,ag⟩ with ⟨b,bg,s⟩|k
  · obtain ⟨d,db,dx,gd⟩ := co _ gb
    have wd := (sm.2.1.mem db).transitive _ gd _ (go.transitive _ ag _
      (lim.1.transitive _ ka _ wk))
    have bx := visible_predecessor hw l cl xu (sm.2.1.mem db) wd dx gd gx s
    rcases (succ_iff Z s a).mp ag with u|rfl
    · exact (min b ((read _).mpr ⟨sm.2.1.transitive _ gb _ bg,bx,u⟩) bg).elim
    exact (ax bx).elim
  exact k

theoremₛ SmallLimit_d.cover (sm : SmallLimit_d (pairs Z) ω κ β)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω τ U L)
    (cl : Floor_d (pairs Z) ω U X) (xu : M.MemberSubset X U) (co : CofinalTrace_d β X)
    (wk : M.mem ω κ) (kx : M.mem κ X) (sub : M.MemberSubset κ X) : M.MemberSubset β X := by
  intro z zb
  obtain ⟨t,tb,tx,zt⟩ := co _ zb
  obtain ⟨a,ab,ta,ka,al,A,N,g,all⟩ := sm.2.2 _ tb
  obtain ⟨f,fa,inj⟩ := all _ ta
  obtain ⟨d,db,dx,ad⟩ := co _ ab
  obtain ⟨γ,_,gx,dg,gl⟩ := sm.visible hw l cl xu co wk db
  have kd := (sm.2.1.mem db).transitive _ ad _ ka
  have wd := (sm.2.1.mem db).transitive _ kd _ wk
  obtain ⟨V,S,Y,c⟩ := visible_layer hw l cl xu gx (gl.1.transitive _ dg _ wd) gl
  obtain ⟨D,R,h⟩ := layer_ex Z (sm.2.1.mem db) ((sm.2.1.mem db).transitive _ wd)
  have dy := (c.cut _).mpr ⟨index_carrier hw l h cl dx (xu _ dx),h.mem c.layer hw dg⟩
  have ht := (h.stage hw).2.2.2
  exact c.downward dy (h.tr hw) (ht.sub _ ((sm.2.1.mem db).transitive _ ad _ ta))
    (ht.sub _ kd) tx kx sub ((g.grows h hw ad).1 _ fa) inj _ zt

end InfinitaryCombinatorics.Jensen.Morass
