import Formalizations.UniversalNull.CompletedInsertion

/-! Correctness of the common product square. Project a regular open
event by regularizing its direct image. In a relative product, the
projection to the other side is the pullback of that very value. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}

variable {C O N Q u v o : M.Domain}

section
variable (M : Structure.{u})
set_predicate ContainsImage_d / containsImage_m (p X Y) in M :=
  ⟪∀ x ∈ X, ∀ i, entry_sat_l(x,i,p) → i ∈ Y⟫

set_predicate Projects_d / projects_m (I T p X Y) in M :=
  ⟪ropen_sat_l(I,T,I,Y) ∧ ContainsImage_d(p,X,Y) ∧
    ∀ W, ropen_sat_l(I,T,I,W) → ContainsImage_d(p,X,W) → Y ⊆ W⟫
end

theoremₛ regular_projection (oi : Cond_order_d M I T I)
    (left : Projection_d pairs D V I T p) (xopen : Ropen_d D V D X) :
    ∃ Y, Projects_d M I T p X Y ∧ ∀ i, M.mem i Y → ∀ j, Below_d M I T I j i →
      ∃ k, Below_d M I T I k j ∧ ∃ d, M.mem d X ∧ ent d k p := by
  obtainₛ U,cut := ⟪i ∈ I | ∃ d ∈ X, entry_sat_l(d,i,p)⟫
  obtain_dep ⟨Y,op,read⟩ := ropen_closure_l zf oi U
  have dense i (h : M.mem i Y) j (ji : Below_d M I T I j i) := by
    exact ((read i).mp h).2.2 j ji
  refine ⟨Y,⟨op,?_,?_⟩,?_⟩
  · intro d dx i di
    have hi := left.1.output_mem_of_pairMember di
    refine (read i).mpr ⟨hi,proper Z hi,?_⟩
    intro j ji
    obtain_dep ⟨e,ed,ej⟩ := lift_below Z left di ji
    exact ⟨j,⟨ji.1,ji.2.1,oi.refl j ji.1⟩,(cut j).mpr
      ⟨ji.1,e,xopen.2.1 d e (xopen.1 d dx).1 ed dx,ej⟩⟩
  · intro W wo up i iy
    apply wo.2.2 i (op.1 i iy).1 (op.1 i iy).2
    intro j ji
    obtain_dep ⟨k,kj,ku⟩ := dense i iy j ji
    obtain_dep ⟨_,d,dx,dk⟩ := (cut k).mp ku
    exact ⟨k,kj,up d dx k dk⟩
  intro i iy j ji
  obtain_dep ⟨k,kj,ku⟩ := dense i iy j ji
  exact ⟨k,kj,((cut k).mp ku).2⟩

theoremₛ common_projection (oi : Cond_order_d M I T I)
    (left : Projection_d pairs D V I T p) (right : Projection_d pairs E J I T q)
    (grid : Grid_d M D V E J p q C H) (coords : Coords_d M C f g)
    (pf : Projection_d pairs C H D V f) (pg : Projection_d pairs C H E J g)
    (xopen : Ropen_d D V D X) (up : Rpull_d C C f X U) :
    ∃ Y W, Projects_d M I T p X Y ∧ Rpull_d E E q Y W ∧ Projects_d M E J g U W := by
  obtain_dep ⟨Y,proj,dense⟩ := regular_projection Z oi left xopen
  obtain_dep ⟨W,pull⟩ := rpull_exists_l zf E E q Y
  have wo := pull_regular Z right pull proj.1
  refine ⟨Y,W,proj,pull,wo,?_,?_⟩
  · intro c cu e ce
    have hc := pg.1.input_mem_of_pairMember ce
    obtain_dep ⟨d,_,a,_,pair,i,di,ai⟩ := (grid.1 c).mp hc
    have cd := (coords.1 c d).mpr ⟨hc,a,pair⟩
    have ca := (coords.2 c a).mpr ⟨hc,d,pair⟩
    have eq := pg.1.1.2 c e a ce ca
    subst e
    exact (read_pull Z right pull ai).mpr (proj.2.1 d ((read_pull Z pf up cd).mp cu) i di)
  intro N no upper e ew
  obtain_dep ⟨_,_,i,ei,iy⟩ := (pull e).mp ew
  apply no.2.2 e (wo.1 e ew).1 (wo.1 e ew).2
  intro a ae
  obtain_dep ⟨j,ji,aj⟩ := lower_below Z right ei ae
  obtain_dep ⟨k,kj,d,dx,dk⟩ := dense i iy j ji
  obtain_dep ⟨b,ba,bk⟩ := lift_below Z right aj kj
  obtain_dep ⟨c,pair⟩ := (pairs).total d b
  have hc := (grid.1 c).mpr ⟨d,(xopen.1 d dx).1,b,ba.1,pair,k,dk,bk⟩
  have cd := (coords.1 c d).mpr ⟨hc,b,pair⟩
  have cb := (coords.2 c b).mpr ⟨hc,d,pair⟩
  exact ⟨b,ba,upper c ((read_pull Z pf up cd).mpr dx) b cb⟩

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Correct_d / correct_m (D V E J I T p q C H) in M using I₀ :=
  ⟪∃ f g r, projection_sat_l(C,H,D,V,f) ∧ projection_sat_l(C,H,E,J,g) ∧
    projection_sat_l(C,H,I,T,r) ∧ coords_sat_l(C,f,g) ∧
    composite_sat_l(f,p,r) ∧ composite_sat_l(g,q,r) ∧
    ∀ X, ropen_sat_l(D,V,D,X) → ∃ U Y W, rpull_sat_l(C,C,f,X,U) ∧
      ropen_sat_l(C,H,C,U) ∧ projects_sat_l(I,T,p,X,Y) ∧
      rpull_sat_l(E,E,q,Y,W) ∧ projects_sat_l(E,J,g,U,W)⟫

set_predicate CorrectInsertion_d / correctInsertion_m () bound in M using I₀ :=
  ⟪∀ H R B J A S U T p g q,
    cond_order_sat_l(H,R,H) → cond_order_sat_l(B,J,B) → cond_order_sat_l(A,S,A) →
    cond_order_sat_l(U,T,U) → projection_sat_l(H,R,B,J,p) → projection_sat_l(B,J,U,T,g) →
    projection_sat_l(A,S,U,T,q) →
    ∃ r L W l D V E K f, projection_sat_l(H,R,U,T,r) ∧ composite_sat_l(p,g,r) ∧
      grid_sat_l(B,J,A,S,g,q,L,W) ∧ cond_order_sat_l(L,W,L) ∧
      projection_sat_l(L,W,B,J,l) ∧
      grid_sat_l(H,R,A,S,r,q,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      grid_sat_l(H,R,L,W,p,l,E,K) ∧ cond_order_sat_l(E,K,E) ∧
      iso_sat_l(p,D,V,E,K,f) ∧ diagram_sat_l(H,R,A,S,L,W,l,D,V,E,K,f) ∧
      Correct_d(B,J,A,S,U,T,g,q,L,W) ∧ Correct_d(H,R,A,S,U,T,r,q,D,V) ∧
      Correct_d(H,R,L,W,B,J,p,l,E,K)⟫
end

theoremₛ correct_grid (oi : Cond_order_d M I T I)
    (left : Projection_d pairs D V I T p) (right : Projection_d pairs E J I T q)
    (grid : Grid_d M D V E J p q C H) :
    Correct_d pairs D V E J I T p q C H := by
  obtain_dep ⟨f,g,r,pf,pg,pr,coords,fp,gq⟩ := common_coordinates Z left right grid
  refine ⟨f,g,r,pf,pg,pr,coords,fp,gq,?_⟩
  intro X xopen
  obtain_dep ⟨U,up⟩ := rpull_exists_l zf C C f X
  obtain_dep ⟨Y,W,proj,pull,result⟩ := common_projection Z oi left right grid coords pf pg xopen up
  exact ⟨U,Y,W,up,pull_regular Z pf up xopen,proj,pull,result⟩

theoremₛ correct_insertion_in_model : CorrectInsertion_d pairs := by
  intro H R B J A S U T p g q oh ob oa ou top base other
  obtain_dep ⟨r,L,W,l,D,V,E,K,f,proj,comp,mid,ol,pr,flat,od,nest,oe,iso,diag⟩ :=
    completed_insertion_in_model Z H R B J A S U T p g q oh ob oa ou top base other
  exact ⟨r,L,W,l,D,V,E,K,f,proj,comp,mid,ol,pr,flat,od,nest,oe,iso,diag,
    correct_grid Z ou base other mid,correct_grid Z ou proj other flat,
    correct_grid Z ob top pr nest⟩

def correctInsertion : Sentence := ⟨correctInsertion_m,correctInsertion_m_freeClosed⟩

theoremₛ derives_correctInsertion : Derives ZFC correctInsertion := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (correctInsertion_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (correct_insertion_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
