import Formalizations.UniversalNull.ForceFill
import Formalizations.UniversalNull.LaneForest

/-! Transfer a forced density assertion with its exact precision along
a matched pair of conditions. The second component need not be old. -/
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
    (hw : M.IsOmega w) (py : pow P w)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (step : Two_step_d M B R B b A T W C S)
    (reord : Reorders_d M w P B R f g) (fixed : ent b b g)
    (fp : Pieces_d pairs w P X N f) (op : UnaryAction_d pairs w P f h)
    (cf : Check_d M b h d) (named : NamedSpatial_d M B R A T d H)

include Z in
theoremₛ move_fill_at (aut : Aut_d M B R B g) (fix : ent b b g)
    (pq : ent p q g) (ns : Name_d M B s) (sv : Nmap_d M g s v)
    (full : FillAt_d M B R b w k n a r p s) : FillAt_d M B R b w k n a r q v := by
  obtain_dep ⟨W,K,N,U,E,cw,ck,cn,cu,ce,force⟩ := full
  have hb := (aut.domain b b fix).1
  have check {x t} (c : Check_d M b x t) := check_name_l M (check_range_l M zf) hb c
  have keep {x t} (c : Check_d M b x t) := aut_check_fixed_l zf aut fix c
  let ρ : Env M 6 := ⟨Surface.sp_cons W (Surface.sp_cons K (Surface.sp_cons N (Surface.sp_cons U (Surface.sp_cons E (Surface.sp_cons s (Fin.elim0)))))),fun _ => B⟩
  let ξ : Env M 6 := ⟨Surface.sp_cons W (Surface.sp_cons K (Surface.sp_cons N (Surface.sp_cons U (Surface.sp_cons E (Surface.sp_cons v (Fin.elim0)))))),fun _ => B⟩
  have env : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases (check cw) (Fin.cases (check ck) (Fin.cases (check cn) (Fin.cases (check cu) (Fin.cases (check ce) (Fin.cases ns (fun i => i.elim0))))))
  have map : ∀ i, Nmap_d M g (ρ.bound i) (ξ.bound i) :=
    Fin.cases (keep cw) (Fin.cases (keep ck) (Fin.cases (keep cn) (Fin.cases (keep cu) (Fin.cases (keep ce) (Fin.cases sv (fun i => i.elim0))))))
  exact ⟨W,K,N,U,E,cw,ck,cn,cu,ce,(aut_forces_closed_l zf aut filled_m filled_m_freeClosed
    ρ ξ env map pq).mp force⟩

include enum onto hw py ord top step reord fixed fp op cf named in
theoremₛ match_fill (names : FactorNames_d M B R A T t)
    (hk : M.mem k w) (hl : M.mem l w) (hn : M.mem n w) (hm : M.mem m w)
    (carry : Carries_d pairs w P f k n a₀ l m a₁)
    (xy : Match_d M B R C g H x y) (xp : KPair_d M x p s) (yq : KPair_d M y q u)
    (full : FillAt_d M B R b w l m a₁ r p s) : FillAt_d M B R b w k n a₀ r q u := by
  obtain_dep ⟨hx,hy,p',s₁,q',u₁,v,xp',yq',pq,sv,vu⟩ := xy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xp xp'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yq yq'
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp hx).1,step.closed⟩
  have nu : Name_d M B u := ⟨W,((two_step_mem_l step yq).mp hy).1,step.closed⟩
  have nv := nmap_name_l M zf (fun a c e => (reord.1.domain a c e).2) sv
  have hq := (reord.1.domain p q pq).2
  have dense := move_fill_at Z reord.1 fixed pq ns sv full
  apply fill_at Z enum onto ord step.base top hq nu
  intro Ω gen gq ι chk inj all u' vU
  obtain_dep ⟨v',vV⟩ := name_value_l (R := R) (z := B) (U := Ω) nv
  obtain_dep ⟨A',vA⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vT⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨H',vH⟩ := name_value_l (R := R) (z := B) (U := Ω) named.2.1
  have act := spatial_value Z ord named gen vA vT (chk h d cf) vH
  have rel := (rel_force_truth_l ord zf gen vV vU vH).mp ⟨q,gq,vu⟩
  exact move_filled Z (preserves_zfc_l ord Z gen) ι inj all hw py hk hl hn hm fp op carry act rel
    ((fill_truth Z ord step.base gen ι chk vV).mp ⟨q,gq,dense⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
