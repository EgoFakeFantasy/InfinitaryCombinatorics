import Formalizations.UniversalNull.Majority
import YesMetaZFC.Model.Forcing.Truth.ClosedReading

/-! Reading the majority of a named random section and transporting
the reading by an automorphism of the first forcing. -/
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
set_predicate MajorityAt_d / majorityAt_m (B R b w U p s) in M :=
  ⟪∃ W I, check_sat_l(b,w,W) ∧ check_sat_l(b,U,I) ∧
    force_closed_read_l[⟨majority_m,majority_m_freeClosed⟩] (rowₛ[W,I,s],B,R,B,p,B)⟫

include Z ord hb gen chk in
theoremₛ majority_truth {s' : (Ext Ω).Domain} (vs : Qval_d M B R B Ω s s') :
    (∃ p, Ω p ∧ MajorityAt_d M B R b w U p s) ↔
      Majority_d (pairing (preserves_zfc_l ord Z gen)) (ι w) (ι U) s' := by
  have law W I (cw : Check_d M b w W) (ci : Check_d M b U I) :=
    let ρ : Env M 3 := ⟨Surface.sp_cons W (Surface.sp_cons I (Surface.sp_cons s (Fin.elim0))),fun _ => B⟩
    let ξ : Env (Ext Ω) 3 := ⟨Surface.sp_cons (ι w) (Surface.sp_cons (ι U) (Surface.sp_cons s' (Fin.elim0))),fun _ => s'⟩
    have vs' : ∀ i, Qval_d M B R B Ω (ρ.bound i) (ξ.bound i) :=
      Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ ci) (Fin.cases vs (fun i => i.elim0)))
    (forcing_closed_truth_l zf ord gen majority_m majority_m_freeClosed ρ ξ vs').trans
      (majority_sat_l (pairing (preserves_zfc_l ord Z gen)) (preserves_zfc_l ord Z gen).1 ξ)
  constructor
  · rintro ⟨p,gp,W,I,cw,ci,h⟩
    exact (law W I cw ci).mp ⟨p,gp,h⟩
  intro dense
  obtain_dep ⟨W,cw,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨I,ci,_⟩ := zf_check_l M zf hb U
  obtain_dep ⟨p,gp,h⟩ := (law W I cw ci).mpr dense
  exact ⟨p,gp,W,I,cw,ci,h⟩

include Z in
theoremₛ aut_majority_at (aut : Aut_d M B R B g) (fix : ent b b g)
    (pq : ent p q g) (ns : Name_d M B s) (sv : Nmap_d M g s v)
    : MajorityAt_d M B R b w U p s ↔ MajorityAt_d M B R b w U q v := by
  have hb := (aut.domain b b fix).1
  have check {x t} (c : Check_d M b x t) := check_name_l M (check_range_l M zf) hb c
  have keep {x t} (c : Check_d M b x t) := aut_check_fixed_l zf aut fix c
  have law W I (cw : Check_d M b w W) (ci : Check_d M b U I) :=
    let ρ : Env M 3 := ⟨Surface.sp_cons W (Surface.sp_cons I (Surface.sp_cons s (Fin.elim0))),fun _ => B⟩
    let ξ : Env M 3 := ⟨Surface.sp_cons W (Surface.sp_cons I (Surface.sp_cons v (Fin.elim0))),fun _ => B⟩
    let env : ∀ i, Name_d M B (ρ.bound i) :=
      Fin.cases (check cw) (Fin.cases (check ci) (Fin.cases ns (fun i => i.elim0)))
    let map : ∀ i, Nmap_d M g (ρ.bound i) (ξ.bound i) :=
      Fin.cases (keep cw) (Fin.cases (keep ci) (Fin.cases sv (fun i => i.elim0)))
    aut_forces_closed_l zf aut majority_m majority_m_freeClosed ρ ξ env map pq
  constructor
  · rintro ⟨W,I,cw,ci,force⟩
    exact ⟨W,I,cw,ci,(law W I cw ci).mp force⟩
  rintro ⟨W,I,cw,ci,force⟩
  exact ⟨W,I,cw,ci,(law W I cw ci).mpr force⟩

include Z in
theoremₛ move_majority_at (aut : Aut_d M B R B g) (fix : ent b b g)
    (pq : ent p q g) (ns : Name_d M B s) (sv : Nmap_d M g s v)
    (big : MajorityAt_d M B R b w U p s) : MajorityAt_d M B R b w U q v := by
  exact (aut_majority_at Z aut fix pq ns sv).mp big

include Z enum onto ord hb top in
theoremₛ majority_at (hp : M.mem p B) (ns : Name_d M B s)
    (law : ∀ Ω, ∀ g : Generic_d M B R B Ω, Ω p →
      ∀ ι : M.Domain → (Ext Ω).Domain, (∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x)) →
      Function.Injective ι → (∀ q v, (Ext Ω).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v) →
      ∀ s', Qval_d M B R B Ω s s' → Majority_d (pairing (preserves_zfc_l ord Z g)) (ι w) (ι U) s') :
    MajorityAt_d M B R b w U p s := by
  obtain_dep ⟨W,cw,nw,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨I,ci,ni,_⟩ := zf_check_l M zf hb U
  refine ⟨W,I,cw,ci,?_⟩
  apply forces_countable_l ord zf enum onto _ majority_m_freeClosed _
    (Fin.cases nw (Fin.cases ni (Fin.cases ns (fun i => i.elim0)))) hp (Insertion.proper Z hp)
  intro Ω g gp ξ v
  obtain_dep ⟨e,ch,all,inj⟩ := check_map_l ord zf g (g.upward p b gp hb (top p hp))
  have ez := preserves_zfc_l ord Z g
  apply (majority_sat_l (pairing ez) ez.1 ξ).mpr
  change Majority_d _ (ξ.bound 0) (ξ.bound 1) (ξ.bound 2)
  rw [qval_unique_l (v 0) (ch w W cw),qval_unique_l (v 1) (ch U I ci)]
  exact law Ω g gp e ch inj all _ (v 2)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
