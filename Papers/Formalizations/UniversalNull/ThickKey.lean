import Formalizations.UniversalNull.UnarySection
import Formalizations.UniversalNull.RelativeDensity

/-! Find a keyed cylinder of arbitrarily high relative density. The
payload outside the displayed prefix is still the full probability
space. Null exceptions pull back twice without any extra coordinate. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate KeyDensity_d / keyDensity_m (w P A k n a U) in M using I₀ :=
  ⟪∀ t ∈ P, t ∉ U → ∀ x ∈ P, attach_sat_l(w,n,a,t,x) →
    ∀ y ∈ P, unary_sat_l(w,k,x,y) → y ∈ A⟫

variable (hw : M.IsOmega w) (py : pow P w)
include hw py

theoremₛ thick_key_from (meas : Meas_d pairs w P A) (pos : ¬ Null_d pairs w P A) (hr : M.mem r w)
    (hd : M.mem d w) :
    ∃ k, M.mem k w ∧ ∃ n, M.mem n w ∧ M.MemberSubset d n ∧ ∃ a U, M.MemberSubset a n ∧
      Error_d pairs w P r U ∧
      KeyDensity_d pairs w P A k n a U := by
  obtain_dep ⟨k,hk,j,hj,s,X,pull,nx⟩ := positive_key Z hw py meas.1 pos
  obtain_dep ⟨n,hn,dn,a,_,an,U,err,thick⟩ :=
    relative_density Z hw py (pull_meas Z hw py hj meas pull) nx hr hd
  refine ⟨k,hk,n,hn,dn,a,U,an,err,?_⟩
  rintro t ht no x hx tx y hy ⟨l,_,sl,xy⟩
  have eq := Z.1.eq_of_same_members l j (fun i => (sl i).trans (s i).symm)
  subst l
  exact (pull_member Z hw py hj meas.1 pull hx hy xy).mp (thick t ht no x hx tx)

theoremₛ thick_key (meas : Meas_d pairs w P A) (pos : ¬ Null_d pairs w P A) (hr : M.mem r w) :
    ∃ k, M.mem k w ∧ ∃ n, M.mem n w ∧ ∃ a U, Error_d pairs w P r U ∧
      KeyDensity_d pairs w P A k n a U := by
  obtain_dep ⟨k,hk,n,hn,_,a,U,_,err,ok⟩ := thick_key_from Z hw py meas pos hr hr
  exact ⟨k,hk,n,hn,a,U,err,ok⟩

theoremₛ null_key (hk : M.mem k w) (hn : M.mem n w) (a : M.Domain)
    (nul : Null_d pairs w P B) :
    ∃ W, Null_d pairs w P W ∧
      ∀ t, M.mem t P → ¬ M.mem t W → ∀ x, M.mem x P → Attach_d pairs w n a t x →
        ∀ y, M.mem y P → Unary_d pairs w k x y → ¬ M.mem y B := by
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 k hk
  obtain_dep ⟨X,pull⟩ := pull_exists Z w P j k B
  obtain_dep ⟨W,part⟩ := pull_exists Z w P n a X
  have nx := pull_null Z hw py hj nul pull
  refine ⟨W,pull_null Z hw py hn nx part,?_⟩
  rintro t ht no x hx tx y hy ⟨l,_,sl,xy⟩ hit
  have eq := Z.1.eq_of_same_members l j (fun i => (sl i).trans (s i).symm)
  subst l
  exact no ((part t).mpr ⟨ht,x,(pull x).mpr ⟨hx,y,hit,xy⟩,tx⟩)

theoremₛ common_tail :
    ∃ r, M.mem r w ∧ ∀ U V W, Error_d pairs w P r U → Error_d pairs w P r V →
      Null_d pairs w P W → ∃ t, M.mem t P ∧ ¬ M.mem t U ∧ ¬ M.mem t V ∧ ¬ M.mem t W := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨i,si,hi⟩ := hw.1.2 o ho
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨r,sr,hr⟩ := hw.1.2 j hj
  refine ⟨r,hr,?_⟩
  intro U V W eu ev nw
  obtain_dep ⟨Y,ey,un⟩ := error_add Z hw py hr sr.predecessor_mem eu ev
  obtain_dep ⟨T,op,lt,wt⟩ := nw.2 j hj
  obtain_dep ⟨S,es,join⟩ := error_add Z hw py hj sj.predecessor_mem ey ⟨op,lt⟩
  have hole : ∃ t, M.mem t P ∧ ¬ M.mem t S := by
    apply Classical.byContradiction
    intro no
    exact full_large Z hw py si.predecessor_mem (es.2 P (CantorMass.full hw P)
      (fun t ht => Classical.byContradiction fun h => no ⟨t,ht,h⟩))
  obtain_dep ⟨t,ht,out⟩ := hole
  exact ⟨t,ht,fun u => out ((join t).mpr (.inl ((un t).mpr (.inl u)))),
    fun v => out ((join t).mpr (.inl ((un t).mpr (.inr v)))),
    fun h => out ((join t).mpr (.inr (wt t h)))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
