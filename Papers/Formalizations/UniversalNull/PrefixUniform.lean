import Formalizations.UniversalNull.PrefixCompression

/-! One finite threshold for the whole product box, independent
of all target inputs. The common Boolean lower bound is the principal
regular open of the forest condition selected before the layout. -/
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

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Near_d / near_m (P C I t E) in M using K₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(E,C,P) ∧
    ∀ c x y, entry_sat_l(c,x,I) → entry_sat_l(c,y,E) → CantorMass.agree_sat_l(t,x,y)⟫

set_predicate Uniform_d / uniform_m (w P A S F G r q C I a W) in M using K₀ :=
  ⟪∀ m ∈ w, a ⊆ m → ∀ E, Near_d(P,C,I,a,E) →
    ∃ f ∈ F, ∃ h ∈ G, ∃ U ∈ A, entry_sat_l(f,h,r) ∧ entry_sat_l(q,U,h) ∧
      entry_sat_l(W,U,S) ∧ sends_sat_l(w,P,C,E,m,f)⟫
end

theoremₛ uniform_of_stable (hw : M.IsOmega w) (power : pow P w)
    (cart : M.IsCartesianProduct pairs X w P)
    (fam : Family_d pairs w P X F) (act : M.IsSetFunctionFromTo pairs r F G)
    (stabilize : ∀ f h, ent f h r →
      (∀ k x l y, Point_d M f k x l y → k = l ∧ CantorMass.Agree_d M n x y) →
      ∃ U, M.mem U A ∧ ent q U h ∧ ent W U S)
    (hn : M.mem n w) (hN : M.mem N w) (lay : Layout_d M P n N C)
    (fin : Finite_d pairs w C) (ht : M.mem t w) (inj : M.IsSetInjectionFromTo pairs I C P)
    (box : ∀ E, Near_d pairs P C I t E → Targets_d pairs P n C E)
    : ∃ a, M.mem a w ∧ M.MemberSubset n a ∧
      (∀ E, Near_d pairs P C I a E → Targets_d pairs P n C E) ∧
      Uniform_d pairs w P A S F G r q C I a W := by
  have self : Near_d pairs P C I t I := by
    refine ⟨inj.1,?_⟩
    intro c x y cx cy
    rw [inj.1.1.2 c x y cx cy]
    exact fun _ _ => Iff.rfl
  obtain_dep ⟨i,hi,ni,dist⟩ := target_depth Z hw power hN fin (box I self)
  obtain_dep ⟨u,hu,tu,iu⟩ := join_nat Z hw ht hi
  obtain_dep ⟨a,ha,na,ua⟩ := join_nat Z hw hn hu
  have ta : M.MemberSubset t a := fun s h => ua s (tu s h)
  have ia : M.MemberSubset i a := fun s h => ua s (iu s h)
  refine ⟨a,ha,na,fun E close => box E ⟨close.1,fun c x y cx cy => trim ta (close.2 c x y cx cy)⟩,?_⟩
  intro m hm am E close
  have near : Near_d pairs P C I t E := ⟨close.1,fun c x y cx cy => trim ta (close.2 c x y cx cy)⟩
  have nm : M.MemberSubset N m := fun s hs => am s (ia s (ni s hs))
  have sep c d x y (cx : ent c x E) (dy : ent d y E) (eq : CantorMass.Agree_d M m x y) : c = d := by
    obtain_dep ⟨u,_,cu⟩ := inj.1.2.2 c (near.1.input_mem_of_pairMember cx)
    obtain_dep ⟨v,_,dv⟩ := inj.1.2.2 d (near.1.input_mem_of_pairMember dy)
    exact dist a ia c d u v cu dv (link (close.2 c u x cu cx)
      (link (trim am eq) (flip (close.2 d v y dv dy))))
  obtain_dep ⟨B,suc,hB⟩ := hw.1.2 m hm
  obtain_dep ⟨H,read⟩ := arrows Z hw hN hm lay (box E near)
  obtain ⟨mat,inside⟩ := disjoint Z hw hm nm lay (box E near) sep read suc
  obtain_dep ⟨f,hf,_,exchange⟩ := exchange_pieces Z hw power cart hB mat fam
  obtain_dep ⟨h,hh,fh⟩ := act.2.2 f hf
  obtain_dep ⟨U,hu,qu,wu⟩ := stabilize f h fh (fun k x l y xy =>
    exchange_cell Z inside ((exchange k x l y).mp xy).2.2.2.2)
  exact ⟨f,hf,h,hh,U,hu,fh,qu,wu,sends Z hw hN lay read exchange⟩

theoremₛ uniform (hw : M.IsOmega w) (power : pow P w)
    (sys : System_d pairs w P X T R b D V) (reg : Regular_d M D V A S z)
    (fam : Family_d pairs w P X F) (act : Acts_d pairs w P D V A S F G r)
    (hq : M.mem q A) (principal : Rpr_d D V D p W)
    (fixes : ∀ f h, Induces_d pairs w P D V A S f h →
      (∀ k x l y, Point_d M f k x l y → k = l ∧ CantorMass.Agree_d M n x y) →
      ∀ U, ent q U h → M.mem p U)
    (hn : M.mem n w) (hN : M.mem N w) (lay : Layout_d M P n N C)
    (fin : Finite_d pairs w C) (ht : M.mem t w) (inj : M.IsSetInjectionFromTo pairs I C P)
    (box : ∀ E, Near_d pairs P C I t E → Targets_d pairs P n C E)
    : ∃ a, M.mem a w ∧ M.MemberSubset n a ∧
      (∀ E, Near_d pairs P C I a E → Targets_d pairs P n C E) ∧
      Uniform_d pairs w P A S F G r q C I a W := by
  apply uniform_of_stable Z hw power sys.1 fam act.1 _ hn hN lay fin ht inj box
  intro f h fh cell
  have induced := ((act.2.2 f h).mp fh).2
  obtain_dep ⟨g,_,_,lift⟩ := induced
  obtain_dep ⟨U,hu,qu⟩ := lift.1.1.1.2.2 q hq
  have pu := fixes f h ((act.2.2 f h).mp fh).2 cell U qu
  exact ⟨U,hu,qu,(reg.2.2 W U).mpr ⟨(reg.1 W).mpr principal.1,hu,
    principal.2.2 U ((reg.1 U).mp hu) pu⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
