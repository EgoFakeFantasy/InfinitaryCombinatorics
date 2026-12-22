import Formalizations.UniversalNull.Reassociation

/-! Completing the insertion square. We use the pullback along
(h,a) ↦ (h,(p(h),a)) to identify the two tops. Both coordinates
commute on all Boolean elements, including those not represented by
single conditions. -/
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
variable (I₀ : kpair_convention_l.Interpretation M)
/-- F pulls E-events back to D-events. The two further maps embed
events on the common coordinate H into E and D. -/
set_predicate Commutes_d / commutes_m (D E H R f g h B T A S z F) in M using I₀ :=
  ⟪composite_sat_l(f,g,h) ∧
    ∃ C J G L I N, regular_sat_l(H,R,C,J,z) ∧ BooleanZF.cba_sat_l(C,J,z) ∧
      embedding_sat_l(E,g,C,J,z,B,T,G,L) ∧ embedding_sat_l(D,h,C,J,z,A,S,I,N) ∧
      composite_sat_l(G,F,I)⟫
end

theoremₛ commute (od : Cond_order_d M D V D) (oe : Cond_order_d M E K E)
    (oh : Cond_order_d M H R H)
    (left : Projection_d pairs D V E K f) (right : Projection_d pairs E K H R g)
    (direct : Projection_d pairs D V H R h) (comp : Composite_d M f g h)
    (rd : Regular_d M D V A S z) (re : Regular_d M E K B T z)
    (ca : BooleanZF.Cba_d pairs A S z) (cb : BooleanZF.Cba_d pairs B T z)
    (ef : Embedding_d pairs D f B T z A S F U) :
    Commutes_d pairs D E H R f g h B T A S z F := by
  obtain_dep ⟨L,⟨C,J,G,rh,cc,eg⟩,_,_⟩ := complete_coordinate Z oe oh right re cb
  obtain_dep ⟨I,N,eh⟩ := cylinder_in_model Z D V H R h C J z A S od oh direct rh rd cc ca
  exact ⟨comp,C,J,G,L,I,N,rh,cc,eg,eh,compose_embeddings Z left comp ef eg eh⟩

/-- The two projections from the nested product can be compared
directly with those from the flat product before taking completions. -/
theoremₛ coordinates_after (iso : Iso_d pairs p D V E K f)
    (flat : Coords_d M D a b) (outer : Coords_d M E c d)
    (inner : Coords_d M L l m) (pd : Projection_d pairs E K L W d)
    (pg : Projection_d pairs E K A S g) (path : Composite_d M d m g) :
    Composite_d M f c a ∧ Composite_d M f g b := by
  have fn := iso.1.1.1
  have both x y (xy : ent x y f) : (∀ i, ent x i a ↔ ent y i c) ∧
      (∀ i, ent x i b ↔ ent y i g) := by
    obtain_dep ⟨h,u,v,t,xhu,_,tvu,yht⟩ := iso.2.1 x y xy
    have hx := fn.input_mem_of_pairMember xy
    have hy := fn.output_mem_of_pairMember xy
    have yt := (outer.2 y t).mpr ⟨hy,h,yht⟩
    have tu := (inner.2 t u).mpr ⟨pd.1.output_mem_of_pairMember yt,v,tvu⟩
    have yg := (path y u).mpr ⟨t,yt,tu⟩
    constructor
    · intro i
      constructor
      · intro xi
        obtain_dep ⟨_,_,pair⟩ := (flat.1 x i).mp xi
        exact (kpair_injective_l M xhu pair).1 ▸ (outer.1 y h).mpr ⟨hy,t,yht⟩
      intro yi
      obtain_dep ⟨_,_,pair⟩ := (outer.1 y i).mp yi
      exact (kpair_injective_l M yht pair).1 ▸ (flat.1 x h).mpr ⟨hx,u,xhu⟩
    intro i
    constructor
    · intro xi
      obtain_dep ⟨_,_,pair⟩ := (flat.2 x i).mp xi
      exact (kpair_injective_l M xhu pair).2 ▸ yg
    intro yi
    exact (pg.1.1.2 y u i yg yi) ▸ (flat.2 x u).mpr ⟨hx,h,xhu⟩
  constructor
  · intro x i
    refine ⟨?_,fun ⟨y,xy,yi⟩ => ((both x y xy).1 i).mpr yi⟩
    intro xi
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x ((flat.1 x i).mp xi).1
    exact ⟨y,xy,((both x y xy).1 i).mp xi⟩
  intro x i
  refine ⟨?_,fun ⟨y,xy,yi⟩ => ((both x y xy).2 i).mpr yi⟩
  intro xi
  obtain_dep ⟨y,_,xy⟩ := fn.2.2 x ((flat.2 x i).mp xi).1
  exact ⟨y,xy,((both x y xy).2 i).mp xi⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
