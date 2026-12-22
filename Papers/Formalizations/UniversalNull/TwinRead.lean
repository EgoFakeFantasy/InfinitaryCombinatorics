import Formalizations.UniversalNull.ForestRead
import Formalizations.UniversalNull.Ordinary
import Formalizations.UniversalNull.Generic

/-! The two readings here use the two projected filters of one ordinary
product generic. Even on a square with identical labels neither copy
may be replaced by an independently chosen ground approximation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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

open Insertion
variable {C : M.Domain} {Ω : M.Domain → Prop}

include Z in
theoremₛ decide_in_filter (bits : RowQuotient.Bits M w T R H K)
    (gen : Generic_d M T R T Ω) (gp : Ω p) (hi : M.mem i w) :
    ∃ r, M.mem r T ∧ ent r p R ∧ ∀ a, M.mem a T → ent a r R →
      (ent i a H ↔ ∃ v, Ω v ∧ ent i v H) := by
  obtainₛ A,ans := ⟪v ∈ T | RowQuotient.answer_sat_l(H,K,i,v)⟫
  obtain_dep ⟨v,gv,av⟩ := gen.meets p gp A (by
    intro h hh
    obtain_dep ⟨q,hq,qh,d⟩ := bits.decide h hh.1 i hi
    exact ⟨q,⟨hq,proper Z hq,qh⟩,(ans q).mpr ⟨hq,d⟩⟩)
  obtain_dep ⟨r,gr,rp,rv⟩ := gen.directed p v gp gv
  have hr := (gen.proper r gr).1
  have hv := (gen.proper v gv).1
  have stable := stable_answer bits hv ((ans v).mp av).2
  refine ⟨r,hr,rp,?_⟩
  intro a ha ar
  rw [stable a ha (bits.trans a r v ha hr hv ar rv)]
  refine ⟨fun h => ⟨v,gv,h⟩,?_⟩
  rintro ⟨d,gd,h⟩
  obtain_dep ⟨u,gu,ud,uv⟩ := gen.directed d v gd gv
  have hu := (gen.proper u gu).1
  exact (stable u hu uv).mp ((bits.down d u (gen.proper d gd).1 hu ud i).1 h)

def Differs (M : Structure.{u}) (w T R H C S f g : M.Domain) : Prop :=
  ∀ Ω, Generic_d M C S C Ω → ∃ i, M.mem i w ∧
    ((∃ a, projected M T R f Ω a ∧ Entry_d M i a H) ↔
      ¬ ∃ a, projected M T R g Ω a ∧ Entry_d M i a H)

theoremₛ split_of_product (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M T R T) (bits : RowQuotient.Bits M w T R H K)
    (sq : Ordinary_d pairs T R T R C S) (co : Cond_order_d M C S C)
    (left : Projection_d pairs C S T R f) (right : Projection_d pairs C S T R g)
    (axes : Coords_d M C f g) (diff : Differs M w T R H C S f g) :
    Split_d M w T R H := by
  intro p hp q hq
  obtain_dep ⟨c,cpq⟩ := (pairs).total p q
  have hc := (sq.1 c).mpr ⟨p,hp,q,hq,cpq⟩
  obtain_dep ⟨Ω,gen,gc⟩ := internal_generic_l co enum onto hc (proper Z hc)
  obtain_dep ⟨i,hi,ne⟩ := diff Ω gen
  have gp : projected M T R f Ω p :=
    ⟨hp,c,p,gc,(axes.1 c p).mpr ⟨hc,q,cpq⟩,ord.refl p hp⟩
  have gq : projected M T R g Ω q :=
    ⟨hq,c,q,gc,(axes.2 c q).mpr ⟨hc,p,cpq⟩,ord.refl q hq⟩
  obtain_dep ⟨r,hr,rp,yes⟩ := decide_in_filter Z bits (project_generic Z ord left gen) gp hi
  obtain_dep ⟨s,hs,sq,no⟩ := decide_in_filter Z bits (project_generic Z ord right gen) gq hi
  refine ⟨r,hr,s,hs,rp,sq,i,hi,?_⟩
  intro a ha d hd ar ds
  exact (yes a ha ar).trans (ne.trans (not_congr (no d hd ds).symm))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
