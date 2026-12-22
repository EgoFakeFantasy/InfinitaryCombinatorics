import Formalizations.UniversalNull.FilledCylinder
import YesMetaZFC.Model.Forcing.Truth.ClosedReading

/-! Forced relative density of a random section in a ground cylinder. -/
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
    (ord : Cond_order_d M B R B) (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B
variable (ι : M.Domain → (Ext Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))

variable (M : Structure.{u}) in
set_predicate FillAt_d / fillAt_m (B R b w k n a r p s) in M :=
  ⟪∃ W K N U E, check_sat_l(b,w,W) ∧ check_sat_l(b,k,K) ∧ check_sat_l(b,n,N) ∧
    check_sat_l(b,a,U) ∧ check_sat_l(b,r,E) ∧
    force_closed_read_l[⟨filled_m,filled_m_freeClosed⟩] (rowₛ[W,K,N,U,E,s],B,R,B,p,B)⟫

include Z ord hb gen chk in
theoremₛ fill_truth {s' : (Ext Ω).Domain} (vs : Qval_d M B R B Ω s s') :
    (∃ p, Ω p ∧ FillAt_d M B R b w k n a r p s) ↔
      Filled_d (pairing (preserves_zfc_l ord Z gen)) (ι w) (ι k) (ι n) (ι a) (ι r) s' := by
  have law W K N U E (cw : Check_d M b w W) (ck : Check_d M b k K) (cn : Check_d M b n N)
      (cu : Check_d M b a U) (ce : Check_d M b r E) :=
    let ρ : Env M 6 := ⟨Surface.sp_cons W (Surface.sp_cons K (Surface.sp_cons N (Surface.sp_cons U (Surface.sp_cons E (Surface.sp_cons s (Fin.elim0)))))),fun _ => B⟩
    let ξ : Env (Ext Ω) 6 := ⟨Surface.sp_cons (ι w) (Surface.sp_cons (ι k) (Surface.sp_cons (ι n) (Surface.sp_cons (ι a) (Surface.sp_cons (ι r) (Surface.sp_cons s' (Fin.elim0)))))),fun _ => s'⟩
    have vs' : ∀ i, Qval_d M B R B Ω (ρ.bound i) (ξ.bound i) :=
      Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ cn) (Fin.cases (chk _ _ cu) (Fin.cases (chk _ _ ce) (Fin.cases vs (fun i => i.elim0))))))
    (forcing_closed_truth_l zf ord gen filled_m filled_m_freeClosed ρ ξ vs').trans
      (filled_sat_l (pairing (preserves_zfc_l ord Z gen)) (preserves_zfc_l ord Z gen).1 ξ)
  constructor
  · rintro ⟨p,gp,W,K,N,U,E,cw,ck,cn,cu,ce,h⟩
    exact (law W K N U E cw ck cn cu ce).mp ⟨p,gp,h⟩
  intro dense
  obtain_dep ⟨W,cw,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨K,ck,_⟩ := zf_check_l M zf hb k
  obtain_dep ⟨N,cn,_⟩ := zf_check_l M zf hb n
  obtain_dep ⟨U,cu,_⟩ := zf_check_l M zf hb a
  obtain_dep ⟨E,ce,_⟩ := zf_check_l M zf hb r
  obtain_dep ⟨p,gp,h⟩ := (law W K N U E cw ck cn cu ce).mpr dense
  exact ⟨p,gp,W,K,N,U,E,cw,ck,cn,cu,ce,h⟩

include Z enum onto ord hb top in
theoremₛ fill_at (hp : M.mem p B) (ns : Name_d M B s)
    (law : ∀ Ω, ∀ g : Generic_d M B R B Ω, Ω p →
      ∀ ι : M.Domain → (Ext Ω).Domain, (∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x)) →
      Function.Injective ι → (∀ q v, (Ext Ω).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v) →
      ∀ s', Qval_d M B R B Ω s s' →
      Filled_d (pairing (preserves_zfc_l ord Z g)) (ι w) (ι k) (ι n) (ι a) (ι r) s') :
    FillAt_d M B R b w k n a r p s := by
  obtain_dep ⟨W,cw,nw,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨K,ck,nk,_⟩ := zf_check_l M zf hb k
  obtain_dep ⟨N,cn,nn,_⟩ := zf_check_l M zf hb n
  obtain_dep ⟨U,cu,nu,_⟩ := zf_check_l M zf hb a
  obtain_dep ⟨E,ce,ne,_⟩ := zf_check_l M zf hb r
  refine ⟨W,K,N,U,E,cw,ck,cn,cu,ce,?_⟩
  apply forces_countable_l ord zf enum onto _ filled_m_freeClosed _
    (Fin.cases nw (Fin.cases nk (Fin.cases nn (Fin.cases nu (Fin.cases ne (Fin.cases ns (fun i => i.elim0))))))) hp (proper Z hp)
  intro Ω g gp ξ v
  obtain_dep ⟨e,ch,all,inj⟩ := check_map_l ord zf g (g.upward p b gp hb (top p hp))
  have ez := preserves_zfc_l ord Z g
  apply (filled_sat_l (pairing ez) ez.1 ξ).mpr
  change Filled_d _ (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) (ξ.bound 3) (ξ.bound 4) (ξ.bound 5)
  rw [qval_unique_l (v 0) (ch w W cw),
    qval_unique_l (v 1) (ch k K ck),
    qval_unique_l (v 2) (ch n N cn),
    qval_unique_l (v 3) (ch a U cu),
    qval_unique_l (v 4) (ch r E ce)]
  exact law Ω g gp e ch inj all _ (v 5)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
