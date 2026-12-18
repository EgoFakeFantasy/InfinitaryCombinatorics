import SplitZero

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω χ I N b F T δ γ X P D V p A w x : M.Domain}

/-- The interval obligation ranges over proper prefixes only. -/
def SplitIntervals (ω b F T γ N X : M.Domain) : Prop :=
  ∀ α B R β C S, M.mem α N → M.mem β N → M.mem β γ → M.MemberSubset α β →
    Entry_d M α B F → Entry_d M α R T → Entry_d M β C F → Entry_d M β S T →
      SplitInterval Z ω α B R b C S N X

include Z in
theorem empty_master {B R} (zero : ∀ x, ¬ M.mem x b) (row : Row_stage_d M b B R b)
    (bn : M.mem b N) : Mstr_d M B R B N b := by
  have nz : b ≠ B := fun eq => KP.mem_irrefl_d kp B (eq ▸ row.base)
  refine ⟨row.base, nz, fun E _ dense r h => ?_⟩
  obtain_dep ⟨s, sb, se⟩ := dense.2 b row.base nz
  have eq := Z.1.eq_of_same_members s b (fun v => ⟨fun he => by
    obtain_dep ⟨i, t, code⟩ := (row.rows s sb.1).graph v he
    exact (zero i ((row.rows s sb.1).domain i t ⟨v, code, he⟩)).elim,
    fun he => (zero v he).elim⟩)
  subst s
  exact ⟨b, se, bn, r, below_refl_l row.order h.1 h.2.1, h.2.2⟩

theorem split_start (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sys : Row_system_d pairs δ F T b) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (hull : Hsub_d pairs ω χ I N) (fn : M.mem F N) (tn : M.mem T N) (bn : M.mem b N)
    (power : M.IsPowerSetOf P ω) (trace : Traced M N b P)
    (splits : ∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X)
    (intervals : SplitIntervals Z ω b F T γ N X)
    {α} (ha : M.mem α γ) (an : M.mem α N) (ba : Entry_d M b α A)
    (hp : M.mem p D) (pn : M.mem p N) (cw : Check_d M b ω w) (cx : Check_d M b X x) :
    ∃ y, SplitThread_d (n := 0) pairs splitFormula (Definable.nilEnv b) F T b D V N A p w x b y := by
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have zero := ord.empty_mem_of_nonempty kp ⟨α, ha⟩ sys.empty
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd zero
  obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z sys hd ha
  have row := sys.stages b B R hb hr
  have next := sys.stages α C S hc hs
  have link := sys.links α γ C S D V hc hs hd hv (ord.transitive.memberSubset ha)
  have master := empty_master Z sys.empty row bn
  have kept := split_zero Z sys.empty row hull (hull_lookup Z hull sys.conditions.2.1 fn bn hb)
    (hull_lookup Z hull sys.relations.2.1 tn bn hr) power trace splits master
  obtain_dep ⟨a, ac, rest⟩ := link.restrict p hp
  obtain_dep ⟨hw, reg, _, hh, _, _, _, _, _, model, sub, elem⟩ := hull
  have aN := selem_restriction_l zf hw reg.isLimitOrdinal hh model.2 sub elem an pn rest
  obtain_dep ⟨m, good, ma, split⟩ := first_split_master Z sys.empty row next master kept
    (intervals b B R α C S bn an ha (fun i h => (sys.empty i h).elim) hb hr hc hs) ac aN
  obtain_dep ⟨K, quot⟩ := row_quot_exists_l zf next.base α D N
  obtain_dep ⟨τ, ct, nt, _⟩ := zf_check_l M zf next.base p
  have mem := row_quot_check_l zf next.order next.base quot hp pn ac rest ct good.1 ma
  obtain_dep ⟨y, code⟩ := (pairs).total m τ
  obtain_dep ⟨W, unit⟩ := KP.exists_singleton kp p
  obtain_dep ⟨η, ce, _⟩ := zf_check_l M zf next.base W
  refine ⟨y, α, C, S, ba, hc, hs, ⟨m, τ, K, code, good, nt, quot, mem⟩,
    (split_state_iff Z enum onto next good.1 code cw cx _).mpr ⟨split, W, η, ?_, ce, ?_⟩⟩
  · intro r h
    exact ((unit r).mp h).symm ▸ (sys.stages γ D V hd hv).order.refl p hp
  exact check_mem_force_l next.order zf next.base ct ce good.1 (next.top m good.1) ((unit p).mpr rfl)
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
