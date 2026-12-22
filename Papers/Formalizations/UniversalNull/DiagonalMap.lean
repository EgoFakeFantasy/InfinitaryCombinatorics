import Formalizations.UniversalNull.DiagonalMatch

/-! Choose representatives once. The resulting map is dense and reflects
order. The action on regular opens is independent of all those choices. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Diagonal_d / diagonal_m (B R C g H D V h) in M using K₀ :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(h,D,D) ∧
    (∀ U W X Y, entry_sat_l(U,X,h) → entry_sat_l(W,Y,h) →
      (entry_sat_l(U,W,V) ↔ entry_sat_l(X,Y,V))) ∧
    ∀ U Y, entry_sat_l(U,Y,h) ↔ U ∈ D ∧ Y ∈ D ∧ ∀ x y,
      matchStep_sat_l(B,R,C,g,H,x,y) → (x ∈ Y ↔ y ∈ U)⟫
end

variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (pool : Name_pool_d M B A t W) (step : Two_step_d M B R B b A T W C S)
    (aut : Aut_d M B R B g) (motion : FibreAut_d M B R A T H)

section
variable
    (forward : ∀ {x}, M.mem x C → ∃ y, M.mem y C ∧ Match_d M B R C g H x y)
    (backward : ∀ {y}, M.mem y C → ∃ x, Match_d M B R C g H x y)
    (preserve : ∀ {x y a d}, Match_d M B R C g H x y → Match_d M B R C g H a d →
      (ent x a S ↔ ent y d S))

include Z forward backward preserve
theoremₛ diagonal_map_of_matches (big : Cond_order_d M C S C) :
    ∃ F, Dmap_d C S C C S C F ∧ ∀ x y, ent x y F → Match_d M B R C g H x y := by
  let η := (((((Definable.nilEnv B).push B).push R).push C).push g).push H
  let φ : BinarySchema 5 := {
    code := closedₛ matchStep_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x y : φ.denote η x y ↔ Match_d M B R C g H x y :=
    readₛ matchStep_sat_l M Z.1 ((η.push x).push y) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := C) (Y := C) (by
    intro x hx
    obtain_dep ⟨y,hy,move⟩ := forward hx
    exact ⟨y,hy,(read x y).mpr move⟩)
  have keep x y xy := (read x y).mp (law x y xy)
  refine ⟨F,dmap_of_order_l big ?_ ?_ fn.1.2 ?_ ?_,keep⟩
  · intro x hx _
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x hx
    exact ⟨y,xy⟩
  · intro x y xy
    have hx := fn.input_mem_of_pairMember xy
    have hy := fn.output_mem_of_pairMember xy
    exact ⟨⟨hx,Insertion.proper Z hx⟩,hy,Insertion.proper Z hy⟩
  · exact fun x a y d xy ad => (preserve
      (keep x y xy) (keep a d ad)).symm
  intro y hy _
  obtain_dep ⟨x,move⟩ := backward hy
  obtain_dep ⟨d,_,xd⟩ := fn.2.2 x move.1
  exact ⟨x,d,xd,(preserve (keep x d xd) move).mp
    (big.refl x move.1)⟩

theoremₛ diagonal_lift_of_matches (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z) :
    ∃ h, Diagonal_d pairs B R C g H D V h := by
  obtain_dep ⟨F,dm,keep⟩ := diagonal_map_of_matches Z forward backward preserve big
  obtain_dep ⟨I,_,_,J,_,_,h,src,_,_,tgt,_,_,bij,_,read⟩ := dm.completion_l zf big big
  have eqI := Z.1.eq_of_same_members I D (fun x => (src x).trans (reg.1 x).symm)
  have eqJ := Z.1.eq_of_same_members J D (fun x => (tgt x).trans (reg.1 x).symm)
  subst I J
  refine ⟨h,bij,?_,?_⟩
  · intro a b c d ac bd
    obtain ⟨ha,x⟩ := (read a c).mp ac
    obtain ⟨hb,y⟩ := (read b d).mp bd
    have hc := bij.1.1.output_mem_of_pairMember ac
    have hd := bij.1.1.output_mem_of_pairMember bd
    have law := x.order_l dm big y ((reg.1 a).mp ha) ((reg.1 b).mp hb)
    exact ⟨fun e => (reg.2.2 c d).mpr ⟨hc,hd,law.mpr ((reg.2.2 a b).mp e).2.2⟩,
      fun e => (reg.2.2 a b).mpr ⟨ha,hb,law.mp ((reg.2.2 c d).mp e).2.2⟩⟩
  intro U Y
  constructor
  · intro uy
    obtain ⟨hu,pull⟩ := (read U Y).mp uy
    refine ⟨hu,bij.1.1.output_mem_of_pairMember uy,?_⟩
    intro x y xy
    have xx := big.refl x xy.1
    have ne := Insertion.proper Z xy.1
    have op := (reg.1 U).mp hu
    constructor
    · intro hx
      obtain_dep ⟨_,_,a,xa,au⟩ := (pull x).mp hx
      have ya := (preserve xy (keep x a xa)).mp xx
      exact op.2.1 a y (keep x a xa).2.1 ⟨xy.2.1,Insertion.proper Z xy.2.1,ya⟩ au
    intro hy
    obtain_dep ⟨a,xa⟩ := dm.total x xy.1 ne
    have ay := (preserve (keep x a xa) xy).mp xx
    have ha := (keep x a xa).2.1
    exact (pull x).mpr ⟨xy.1,ne,a,xa,op.2.1 y a xy.2.1 ⟨ha,Insertion.proper Z ha,ay⟩ hy⟩
  rintro ⟨hu,hy,law⟩
  refine (read U Y).mpr ⟨hu,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨hc,ne⟩ := ((reg.1 Y).mp hy).1 x hx
    obtain_dep ⟨a,xa⟩ := dm.total x hc ne
    exact ⟨hc,ne,a,xa,(law x a (keep x a xa)).mp hx⟩
  rintro ⟨_,_,a,xa,ha⟩
  exact (law x a (keep x a xa)).mpr ha
end

include Z enum onto ord names aut motion step top pool
theoremₛ diagonal_map (big : Cond_order_d M C S C) :
    ∃ F, Dmap_d C S C C S C F ∧ ∀ x y, ent x y F → Match_d M B R C g H x y :=
  diagonal_map_of_matches Z (match_forward Z enum onto ord top names pool step aut motion)
    (match_backward Z enum onto ord top names pool step aut motion)
    (match_order Z enum onto ord names step aut motion) big

theoremₛ diagonal_lift (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z) :
    ∃ h, Diagonal_d pairs B R C g H D V h :=
  diagonal_lift_of_matches Z (match_forward Z enum onto ord top names pool step aut motion)
    (match_backward Z enum onto ord top names pool step aut motion)
    (match_order Z enum onto ord names step aut motion) big reg

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
