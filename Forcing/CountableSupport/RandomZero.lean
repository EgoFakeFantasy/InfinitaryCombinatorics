import RandomReadSeed
import SplitZero

/-! Starting the random preservation induction at the empty forcing. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

theoremₛ reflect_func {L : Structure.{u}} (z : L.Models ZFC)
    (e : M.Domain → L.Domain) (inj : Function.Injective e)
    (all : ∀ a y, L.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    (fn : L.IsSetFunctionFromTo (pairing z) (e f) (e A) (e T)) : func f A T := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  have mem {a b} : L.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  have total i (hi : M.mem i A) : ∃ v, M.mem v T ∧ ent i v f := by
    obtain_dep ⟨y,ht,iy⟩ := fn.2.2 _ (mem.mpr hi)
    obtain ⟨v,hv,rfl⟩ := (all T y).mp ht
    exact ⟨v,hv,(edge i v f).mpr iy⟩
  refine ⟨⟨?_,fun i x y ix iy => inj (fn.1.2 _ _ _
    ((edge i x f).mp ix) ((edge i y f).mp iy))⟩,?_,total⟩
  · intro p hp
    obtain_dep ⟨y,z',pr⟩ := fn.1.1 _ (mem.mpr hp)
    obtain_dep ⟨i,v,iv,_,_⟩ := image_kpair_pull_l kp z.1 e inj all pr
    exact ⟨i,v,iv⟩
  intro i
  constructor
  · intro hi
    obtain_dep ⟨v,_,iv⟩ := total i hi
    exact ⟨v,iv⟩
  rintro ⟨v,iv⟩
  exact mem.mp ((fn.2.1 _).mpr ⟨_,(edge i v f).mp iv⟩)

include Z in
theoremₛ trivial (zero : ∀ x, ¬ M.mem x b) (row : Row_stage_d M b B R b)
    {Ω} (gen : Generic_d M B R B Ω) : Ω = (· = b) := by
  obtain_dep ⟨m,gm⟩ := gen.inhabited
  have hm := (gen.proper m gm).1
  have empty p (hp : M.mem p B) a (ha : M.mem a p) : False := by
    obtain_dep ⟨j,s,pair⟩ := (row.rows p hp).graph a ha
    exact zero j ((row.rows p hp).domain j s ⟨a,pair,ha⟩)
  have gb := gen.upward m b gm row.base (row.top m hm)
  funext q
  exact propext ⟨fun h => Z.1.eq_of_same_members q b fun a =>
    iff_of_false (empty q (gen.proper q h).1 a) (empty b row.base a), fun h => h.symm ▸ gb⟩

/-- At zero every test is checked, and the check-name trace places
it in the ground hull. -/
theoremₛ master_zero (zero : ∀ x, ¬ M.mem x b) (row : Row_stage_d M b B R b)
    (hull : Hsub_d pairs w χ I N) (bn : M.mem B N) (rn : M.mem R N)
    (space : M.IsFunctionSpace pairs P w w) (trace : Traced M N b P)
    (alpha : Alphabet_d pairs w E) (pass : Passes_d pairs w E J N x)
    (master : Mstr_d M B R B N m) : Master Z w b B R N E J x m := by
  intro U gen gm ez
  have eq := trivial Z zero row gen
  subst U
  intro e chk Y ng
  obtain ⟨all,inj⟩ := check_info Z row gen rfl e chk
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l row.order zf gen) hull.1
    (fun A => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) A (e w))
  refine ⟨(subset_iff e inj all).mpr pass.1,?_⟩
  intro g gn fg
  obtain ⟨f,rfl⟩ := trivial_check_onto_l row.order zf gen e chk all g
  have fn := reflect_func Z ez e inj all fg
  have old := traced_mem Z hull row bn rn trace gen master gm e chk all inj
    ((space f).mpr fn) ((ng _).mp gn)
  exact fun h => pass.2 f old fn ((recurs_iff Z ez e inj all hull.1 nat alpha).mp h)

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
