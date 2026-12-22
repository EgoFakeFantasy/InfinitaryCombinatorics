import Formalizations.UniversalNull.HalfBounds

/-! In a cylinder of sufficiently high relative density, the original
set has a strict majority and any set disjoint modulo null is small.
These conclusions persist on every finer clopen partition in at
least one child for each individual test. -/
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
variable {A₀ B₀ A₁ B₁ R₀ R₁ U₀ U₁ V₀ V₁ X₀ X₁ Y₀ Y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate DominatesBox_d / dominatesBox_m (w P U s) in M using I₀ :=
  ⟪(¬ atMostHalf_sat_l(w,P,U,s)) ∧ ∀ t, (∃ X, (∀ x, x ∈ X ↔ x ∈ t ∧ x ∈ s) ∧
    CantorMass.null_sat_l(w,P,X)) → atMostHalf_sat_l(w,P,U,t)⟫

include hw py
theoremₛ dominates_of_error (cu : Clopen_d M w P U) (large : ¬ Tiny_d pairs w i U)
    (hj : M.mem j w) (ij : M.mem i j) (hk : M.mem k w) (jk : M.mem j k)
    (hl : M.mem l w) (kl : M.mem k l) (err : Error_d pairs w P l V)
    (cov : ∀ x, M.mem x U → ¬ M.mem x V → M.mem x s) : DominatesBox_d pairs w P U s := by
  have sub := ((hw.isOrdinal kp).mem hl).transitive.memberSubset kl
  refine ⟨high_of_thick Z hw py large hj ij hk jk (error_weaken Z err sub) cov,?_⟩
  rintro t ⟨X,cut,nul⟩
  obtain_dep ⟨W,op,light,cover⟩ := nul.2 l hl
  obtain_dep ⟨D,small,un⟩ := error_add Z hw py hl kl err ⟨op,light⟩
  refine half_of_thin Z hw py large hj ij hk jk small ?_ cu
  intro x hx xu
  by_cases h : M.mem x V
  · exact (un x).mpr (.inl h)
  exact (un x).mpr (.inr (cover x ((cut x).mpr ⟨hx,cov x xu h⟩)))

theoremₛ dominant_tube (meas : Meas_d pairs w P s) (pos : ¬ Null_d pairs w P s)
    (hd : M.mem d w) :
    ∃ n, M.mem n w ∧ M.MemberSubset d n ∧ ∃ a, M.mem a P ∧ M.MemberSubset a n ∧
      ∀ U, Tube_d M P n a U → DominatesBox_d pairs w P U s := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨p,sp,hp⟩ := hw.1.2 o ho
  obtain_dep ⟨q,sq,hq⟩ := hw.1.2 p hp
  obtain_dep ⟨r,sr,hr⟩ := hw.1.2 q hq
  obtain_dep ⟨t,st,ht⟩ := hw.1.2 r hr
  obtain_dep ⟨n,hn,dn,a,ha,an,W,err,hit⟩ := relative_density Z hw py meas pos ht hd
  refine ⟨n,hn,dn,a,ha,an,?_⟩
  intro U cyl
  have wo := hw.isOrdinal kp
  obtain_dep ⟨i,ni,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hp)
  obtain_dep ⟨j,nj,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hq)
  obtain_dep ⟨k,nk,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hr)
  obtain_dep ⟨l,nl,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem ht)
  have full : Slice_d pairs w P n a P U := by
    intro y
    refine (cyl y).trans ⟨fun h => ⟨h.1,strip Z hw py h.2⟩,?_⟩
    rintro ⟨hy,x,_,xy⟩
    exact ⟨hy,xy.1⟩
  have large : ¬ Tiny_d pairs w i U := fun e => full_large Z hw py sp.predecessor_mem
    ((tiny_slice Z hw py hn hp ni (fun _ h => h) full).mpr e)
  obtain_dep ⟨V,push⟩ := slice_exists Z w P n a W
  have small : Error_d pairs w P l V := ⟨push_open Z hw py hn push err.1,
    push_light Z hw py hn ht nl err.1.1 push err.2⟩
  refine dominates_of_error Z hw py (clopen_tube hn cyl) large
    (ZF.ordinalAddition_mem_omega zf pairs hw hn hq nj)
    ((ZF.ordinalAddition_mem_iff zf pairs (wo.mem hq) nj).mpr (.inr ⟨p,sq.predecessor_mem,ni⟩))
    (ZF.ordinalAddition_mem_omega zf pairs hw hn hr nk)
    ((ZF.ordinalAddition_mem_iff zf pairs (wo.mem hr) nk).mpr (.inr ⟨q,sr.predecessor_mem,nj⟩))
    (ZF.ordinalAddition_mem_omega zf pairs hw hn ht nl)
    ((ZF.ordinalAddition_mem_iff zf pairs (wo.mem ht) nl).mpr (.inr ⟨r,st.predecessor_mem,nk⟩))
    small ?_
  intro y hy off
  obtain_dep ⟨yp,x,xp,xy⟩ := (full y).mp hy
  exact hit x xp (fun h => off ((push y).mpr ⟨yp,x,h,xy⟩)) y yp xy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
