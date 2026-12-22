import Formalizations.UniversalNull.PrefixImage

/-! The two pullbacks cancel. The representation on the complete
algebra is covariant for spatial composition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

theoremₛ identity_pieces (hw : M.IsOmega w) (P X : M.Domain) :
    ∃ N, M.mem N w ∧ ∃ f, Pieces_d pairs w P X N f ∧
      ∀ k x l y, Point_d M f k x l y → k = l ∧ x = y := by
  obtain_dep ⟨N,empty,hN⟩ := hw.1.1
  obtain_dep ⟨f,aut,id⟩ := aut_id_l zf X N X
  have eq k x l y (xy : Point_d M f k x l y) : k = l ∧ x = y := by
    obtain_dep ⟨r,s,rx,sy,rs⟩ := xy
    exact kpair_injective_l M rx (((id r s).mp rs).2 ▸ sy)
  exact ⟨N,hN,f,⟨aut_bij_l Z.1 (KP.exists_pair kp) aut,fun k x l y xy =>
    ⟨fun _ => eq k x l y xy,fun hk => (empty k hk).elim⟩⟩,eq⟩

theoremₛ image_comp (sys : System_d pairs w P X T R b D V)
    (reg : Regular_d M D V A S z) (gp : Pieces_d pairs w P X O g)
    (first : Induces_d pairs w P D V A S f a) (second : Induces_d pairs w P D V A S g c)
    (third : Induces_d pairs w P D V A S h d)
    (comp : ∀ k x l y, Point_d M h k x l y ↔ ∃ i t, Point_d M f k x i t ∧ Point_d M g i t l y)
    (xy : ent x y a) (yu : ent y u c) : ent x u d := by
  obtain_dep ⟨i,ai,gi,li⟩ := first
  obtain_dep ⟨j,aj,gj,lj⟩ := second
  obtain_dep ⟨m,am,gm,lm⟩ := third
  apply write_motion Z am lm reg (li.1.1.1.input_mem_of_pairMember xy)
    (lj.1.1.1.output_mem_of_pairMember yu)
  intro p q pq
  obtain ⟨hp,hq,pq'⟩ := (gm p q).mp pq
  obtain_dep ⟨s,ps⟩ := aj.total p hp
  have hs := (aj.domain p s ps).2
  have sq : ent s q i := by
    refine (gi s q).mpr ⟨hs,hq,?_⟩
    intro k hk v hv l hl w' hw' vw r
    obtain_dep ⟨n,hn,o,ho,wo⟩ := point_at Z sys.1 gp hl hw'
    have vo := (comp k v n o).mpr ⟨l,w',vw,wo⟩
    exact (pq' k hk v hv n hn o ho vo r).trans
      (((gj p s).mp ps).2.2 l hl w' hw' n hn o ho wo r).symm
  exact (read_motion Z aj lj yu ps).trans (read_motion Z ai li xy sq)

theoremₛ image_inverse (reg : Regular_d M D V A S z)
    (first : Induces_d pairs w P D V A S f a) (second : Induces_d pairs w P D V A S g c)
    (back : ∀ k x l y, Point_d M g k x l y ↔ Point_d M f l y k x)
    (xy : ent x y a) : ent y x c := by
  obtain_dep ⟨i,ai,gi,li⟩ := first
  obtain_dep ⟨j,aj,gj,lj⟩ := second
  apply write_motion Z aj lj reg (li.1.1.1.output_mem_of_pairMember xy)
    (li.1.1.1.input_mem_of_pairMember xy)
  intro p q pq
  obtain ⟨hp,hq,re⟩ := (gj p q).mp pq
  have qp : ent q p i := (gi q p).mpr ⟨hq,hp,fun k hk v hv l hl u hu vu d =>
    (re l hl u hu k hk v hv ((back l u k v).mpr vu) d).symm⟩
  exact (read_motion Z ai li xy qp).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
