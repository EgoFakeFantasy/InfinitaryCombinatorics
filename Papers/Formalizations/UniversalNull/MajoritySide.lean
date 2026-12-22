import Formalizations.UniversalNull.FiberUnion

/-! A base condition decides a side of the majority test if the
existence of a further witness is constant below it. The bit is w ∈ i,
so the two canonical choices are P and w. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "leB" => Below_d M B R B
variable {A' T' P' s' t' u' v' : (Ext).Domain}
   (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
   (vp : Qval_d M B R B Ω t P')
   (gb : Ω b) (hy : M.mem Y D)
local_alias "hit" => InFiber M Z B R Ω Y
local_alias "ez" => preserves_zfc_l ord Z gen
variable (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)

section
variable (M : Structure.{u})
set_predicate MajorityWitness_d / majorityWitness_m (B R b w Y U p) in M :=
  ⟪∃ x ∈ Y, ∃ q ∈ B, ∃ d ∈ B, ∃ s, kpair_sat_l(x,q,s) ∧
    entry_sat_l(p,q,R) ∧ entry_sat_l(p,d,R) ∧ majorityAt_sat_l(B,R,b,w,U,d,s)⟫
set_predicate HasMajority_d / hasMajority_m (B R b w Y U p) in M :=
  ⟪∃ q ∈ B, entry_sat_l(q,p,R) ∧ MajorityWitness_d(B,R,b,w,Y,U,q)⟫
set_predicate ForceSide_d / forceSide_m (B R b w Y U p i) in M :=
  ⟪∀ q ∈ B, entry_sat_l(q,p,R) → (w ∈ i ↔ HasMajority_d(B,R,b,w,Y,U,q))⟫
end

include ord
theoremₛ witness_down (hp : M.mem p B) (hq : M.mem q B) (qp : ent q p R)
    (h : MajorityWitness_d M B R b w Y U p) : MajorityWitness_d M B R b w Y U q := by
  obtain_dep ⟨x,hx,l,hl,d,hd,s,xl,pl,pd,big⟩ := h
  exact ⟨x,hx,l,hl,d,hd,s,xl,ord.trans q p l hq hp hl qp pl,ord.trans q p d hq hp hd qp pd,big⟩

theoremₛ side_down (hp : M.mem p B) (hq : M.mem q B) (qp : ent q p R)
    (h : ForceSide_d M B R b w Y U p i) : ForceSide_d M B R b w Y U q i :=
  fun r hr rq => h r hr (ord.trans r q p hr hq hp rq qp)

theoremₛ witness_side (hp : M.mem p B) (wi : M.mem w i)
    (h : MajorityWitness_d M B R b w Y U p) : ForceSide_d M B R b w Y U p i :=
  fun q hq qp => iff_of_true wi ⟨q,hq,ord.refl q hq,witness_down ord hp hq qp h⟩

theoremₛ absent_side (hp : M.mem p B) (wi : ¬ M.mem w i) (no : ¬ HasMajority_d M B R b w Y U p) :
    ForceSide_d M B R b w Y U p i := by
  intro q hq qp
  refine iff_of_false wi ?_
  rintro ⟨r,hr,rq,wit⟩
  exact no ⟨r,hr,ord.trans r q p hr hq hp rq qp,wit⟩

theoremₛ opposite_side (hp : M.mem p B) (flip : M.mem w j ↔ ¬ M.mem w i)
    (no : ¬ ForceSide_d M B R b w Y U p i) :
    ∃ q, M.mem q B ∧ ent q p R ∧ ForceSide_d M B R b w Y U q j := by
  apply Classical.byContradiction
  intro none
  apply no
  intro q hq qp
  constructor
  · intro wi
    apply Classical.byContradiction
    intro miss
    exact none ⟨q,hq,qp,absent_side ord hq (fun wj => flip.mp wj wi) miss⟩
  rintro ⟨r,hr,rq,wit⟩
  exact Classical.byContradiction fun bad =>
    none ⟨r,hr,ord.trans r q p hr hq hp rq qp,witness_side ord hr (flip.mpr bad) wit⟩

include Z gen
omit ord in
theoremₛ meet_majority (gp : Ω p) (h : ForceSide_d M B R b w Y U p i) (wi : M.mem w i) :
    ∃ r, Ω r ∧ MajorityWitness_d M B R b w Y U r := by
  obtainₛ J,cut := ⟪r ∈ B | majorityWitness_sat_l(B,R,b,w,Y,U,r)⟫
  obtain_dep ⟨r,gr,hr⟩ := gen.meets p gp J (by
    intro q qp
    obtain_dep ⟨r,hr,rq,wit⟩ := (h q qp.1 qp.2.2).mp wi
    exact ⟨r,⟨hr,Insertion.proper Z hr,rq⟩,(cut r).mpr ⟨hr,wit⟩⟩)
  exact ⟨r,gr,((cut r).mp hr).2⟩

include step reg hy chk in
theoremₛ witness_in_fiber :
    (∃ r, Ω r ∧ MajorityWitness_d M B R b w Y U r) ↔
    (∃ s', hit s' ∧ Majority_d (pairing ez) (ι w) (ι U) s') := by
  constructor
  · rintro ⟨r,gr,x,hx,p,hp,d,hd,s,xp,rp,rd,big⟩
    obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω)
      (show Name_d M B s from ⟨W,((two_step_mem_l step xp).mp (((reg.1 Y).mp hy).1 x hx).1).1,step.closed⟩)
    exact ⟨s',⟨x,p,s,hx,gen.upward r p gr hp rp,xp,vs⟩,
      (majority_truth Z ord step.base gen ι chk vs).mp ⟨d,gen.upward r d gr hd rd,big⟩⟩
  rintro ⟨s',⟨x,p,s,hx,gp,xp,vs⟩,big⟩
  obtain_dep ⟨d,gd,atD⟩ := (majority_truth Z ord step.base gen ι chk vs).mpr big
  obtain_dep ⟨r,gr,rp,rd⟩ := gen.directed p d gp gd
  exact ⟨r,gr,x,hx,p,(gen.proper p gp).1,d,(gen.proper d gd).1,s,xp,rp,rd,atD⟩

include step reg hy chk in
theoremₛ side_value (hp : Ω p) (side : ForceSide_d M B R b w Y U p i) :
    M.mem w i ↔ ∃ s', hit s' ∧ Majority_d (pairing ez) (ι w) (ι U) s' := by
  rw [← witness_in_fiber Z ord step reg gen hy ι chk]
  refine ⟨meet_majority Z gen hp side,?_⟩
  rintro ⟨r,gr,wit⟩
  obtain_dep ⟨q,gq,qp,qr⟩ := gen.directed p r hp gr
  have hq := (gen.proper q gq).1
  exact (side q hq qp).mpr ⟨q,hq,ord.refl q hq,witness_down ord (gen.proper r gr).1 hq qr wit⟩

omit gen in
include enum onto step reg hy top in
theoremₛ side_of_values (hp : M.mem p B)
    (read : ∀ Ω, ∀ g : Generic_d M B R B Ω, Ω p → Ω b →
      ∀ ι : M.Domain → (extension_l M zf B R B Ω).Domain,
      (∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x)) →
      Function.Injective ι → (∀ q v, (extension_l M zf B R B Ω).mem v (ι q) ↔
        ∃ x, M.mem x q ∧ ι x = v) →
      (M.mem w i ↔ ∃ s', InFiber M Z B R Ω Y s' ∧
        Majority_d (pairing (preserves_zfc_l ord Z g)) (ι w) (ι U) s')) :
    ForceSide_d M B R b w Y U p i := by
  obtainₛ K,single := ⟪{w}⟫
  obtainₛ J,cut := ⟪x ∈ K | x ∉ i⟫
  have flip : M.mem w J ↔ ¬ M.mem w i := (cut w).trans (and_iff_right ((single w).mpr rfl))
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨q,hq,qp,side⟩ := opposite_side ord hp flip no
  obtain_dep ⟨Ω,g,gq⟩ := internal_generic_l ord enum onto hq (Insertion.proper Z hq)
  have gp := g.upward q p gq hp qp
  have gb := g.upward p b gp step.base (top p hp)
  obtain_dep ⟨e,ch,all,inj⟩ := check_map_l ord zf g gb
  have self := (read Ω g gp gb e ch inj all).trans
    ((side_value Z ord step reg g hy e ch gq side).symm.trans flip)
  have bad : ¬ M.mem w i := fun h => self.mp h h
  exact bad (self.mpr bad)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
