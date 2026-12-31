import Formalizations.UniversalNull.LaneLocal
import Formalizations.UniversalNull.LaneBound

/-! Every finite layout admits the simultaneous action of every keyed
prefix replacement with its inverse and both absolute continuity bounds. -/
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


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {a' b' x' y' i' j' u' v' : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (pieces : Pieces_d pairs w P X N f)
variable (grid : Bits_d M w C J o e)
variable (fin : Finite_d pairs w C)

theoremₛ shift_reverse (rev : ∀ k x l y, Point_d M g k x l y ↔ Point_d M f l y k x)
    (s : Shift_d pairs w P C J o e N f u v) : Shift_d pairs w P C J o e N g v u :=
  ⟨fun k hk out => (s.1 k hk out).symm,
    fun c hc b y a x tb ta => reverse_stream Z rev (s.2 c hc a x b y ta tb)⟩

include hw py hN pieces grid fin in
theoremₛ lane_admissible (op : Operates_d pairs w P C J o e N f h)
    (inv : Pieces_d pairs w P X N g) (rev : ∀ k x l y, Point_d M g k x l y ↔ Point_d M f l y k x)
    (other : Operates_d pairs w P C J o e N g l) : Admissible_d pairs w P h l := by
  refine local_admissible Z hw py ⟨op.1,other.1,?_,operation_uniform Z hw py hN pieces grid fin op,
    operation_uniform Z hw py hN inv grid fin other⟩ (operation_bits Z hw py hN pieces grid fin op)
    (operation_bits Z hw py hN inv grid fin other)
  intro u v
  constructor
  · intro uv
    exact write_shift Z hw py hN inv grid other (op.1.output_mem_of_pairMember uv)
      (op.1.input_mem_of_pairMember uv) (shift_reverse Z rev (op.2 u v uv))
  intro vu
  have back k x l y := (rev l y k x).symm
  exact write_shift Z hw py hN pieces grid op (other.1.output_mem_of_pairMember vu)
    (other.1.input_mem_of_pairMember vu) (shift_reverse Z back (other.2 v u vu))

include hw py prod hN pieces grid fin in
theoremₛ lane_action :
    ∃ g h l, Pieces_d pairs w P X N g ∧ (∀ k x j y, Point_d M g k x j y ↔ Point_d M f j y k x) ∧
      Operates_d pairs w P C J o e N f h ∧ Operates_d pairs w P C J o e N g l ∧
      Admissible_d pairs w P h l := by
  obtain_dep ⟨g,inv,rev⟩ := reverse_pieces Z pieces
  obtain_dep ⟨h,op⟩ := operation Z hw py prod hN pieces grid
  obtain_dep ⟨l,other⟩ := operation Z hw py prod hN inv grid
  exact ⟨g,h,l,inv,rev,op,other,lane_admissible Z hw py hN pieces grid fin op inv rev other⟩

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Lanes_d / lanes_m () bound in M using K₀ :=
  ⟪∀ w P X N f C J o e,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → N ∈ w → pieces_sat_l(w,P,X,N,f) →
    bits_sat_l(w,C,J,o,e) → finite_sat_l(w,C) →
    ∃ g h l, pieces_sat_l(w,P,X,N,g) ∧ (∀ k x j y, point_sat_l(g,k,x,j,y) ↔ point_sat_l(f,j,y,k,x)) ∧
      operates_sat_l(w,P,C,J,o,e,N,f,h) ∧ operates_sat_l(w,P,C,J,o,e,N,g,l) ∧
      admissible_sat_l(w,P,h,l)⟫

theoremₛ lanes_in_model : Lanes_d pairs :=
  fun _ _ _ _ _ _ _ _ _ hw py prod hn pieces grid fin => lane_action Z hw py prod hn pieces grid fin

def lanes : Sentence := ⟨lanes_m,lanes_m_freeClosed⟩

theoremₛ derives_lanes : Derives ZFC lanes := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (lanes_sat_l I₀ z.1
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (lanes_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
