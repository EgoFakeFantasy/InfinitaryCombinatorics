import Formalizations.UniversalNull.QuotientClass
import Formalizations.UniversalNull.SumLimit

/-! Finite operations on quotient representatives. Joins use density,
since taking the union alone need not give a regular open. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (base : Algebra_d pairs A R o) (locus : Locus_d pairs A R o U Q)
    (res : Restricted_d M Q R V) (reg : Regular_d M Q V C S z)
    (alg : BooleanZF.Cba_d pairs C S z)

include locus reg alg in
theoremₛ class_disjoint (hx : M.mem x A) (hy : M.mem y A)
    (dis : BooleanZF.Meet_d pairs A R x y o)
    (xc : M.mem X C) (yc : M.mem Y C)
    (cx : Class_d M U Q x X) (cy : Class_d M U Q y Y) :
    BooleanZF.Meet_d pairs C S X Y z := by
  have zc := alg.bot_mem
  refine ⟨zc,?_⟩
  intro W wc
  constructor
  · intro wz
    have bot i (wi : M.mem i W) := reg.2.1 i (((reg.2.2 _ _).mp wz).2.2 i wi)
    exact ⟨(reg.2.2 _ _).mpr ⟨wc,xc,fun i wi => (bot i wi).elim⟩,
      (reg.2.2 _ _).mpr ⟨wc,yc,fun i wi => (bot i wi).elim⟩⟩
  rintro ⟨wx,wy⟩
  refine (reg.2.2 _ _).mpr ⟨wc,zc,?_⟩
  intro q qw
  obtain ⟨hq,all⟩ := (cx q).mp (((reg.2.2 _ _).mp wx).2.2 q qw)
  obtain ⟨P,pu,qp⟩ := (locus.2 q).mp hq
  have st := locus.1 P pu
  exact (st.1.2.1 ((st.2.2.1 x hx y hy o dis).mpr
    ⟨all P pu qp,((cy q).mp (((reg.2.2 _ _).mp wy).2.2 q qw)).2 P pu qp⟩)).elim

include base locus res reg in
theoremₛ class_join (hx : M.mem x A) (hy : M.mem y A)
    (join : BooleanZF.Join_d pairs A R x y a)
    (xc : M.mem X C) (yc : M.mem Y C) (dc : M.mem D C)
    (cx : Class_d M U Q x X) (cy : Class_d M U Q y Y) (ca : Class_d M U Q a D) :
    BooleanZF.Join_d pairs C S X Y D := by
  refine ⟨dc,?_⟩
  intro W wc
  have sj P (pu : M.mem P U) := state_join Z base (locus.1 P pu) hx hy join
  constructor
  · intro dw
    have sub := ((reg.2.2 _ _).mp dw).2.2
    exact ⟨(reg.2.2 _ _).mpr ⟨xc,wc,fun p px =>
      sub p ((ca p).mpr ⟨((cx p).mp px).1,fun P pu h =>
        (sj P pu).mpr (.inl (((cx p).mp px).2 P pu h))⟩)⟩,
      (reg.2.2 _ _).mpr ⟨yc,wc,fun p py =>
      sub p ((ca p).mpr ⟨((cy p).mp py).1,fun P pu h =>
        (sj P pu).mpr (.inr (((cy p).mp py).2 P pu h))⟩)⟩⟩
  rintro ⟨xw,yw⟩
  refine (reg.2.2 _ _).mpr ⟨dc,wc,?_⟩
  intro p pd
  have hp := ((ca p).mp pd).1
  apply ((reg.1 _).mp wc).2.2 p hp (Insertion.proper Z hp)
  intro q qp
  have qd := ((reg.1 _).mp dc).2.1 p q hp qp pd
  obtain ⟨P,pu,ps⟩ := (locus.2 q).mp qp.1
  have go {e E} (he : M.mem e A) (ce : Class_d M U Q e E) (ew : ent E W S)
      (ep : M.mem e P) : ∃ d, Below_d M Q V Q d q ∧ M.mem d W := by
    obtain ⟨d,dp,dq,de⟩ := (locus.1 P pu).1.2.2.2 q ps e ep
    have hd := (locus.2 d).mpr ⟨P,pu,dp⟩
    exact ⟨d,⟨hd,Insertion.proper Z hd,(res d q).mpr ⟨hd,qp.1,dq⟩⟩,
      ((reg.2.2 _ _).mp ew).2.2 d ((ce d).mpr
        ⟨hd,fun T tu dt => (locus.1 T tu).2.1 d dt e he de⟩)⟩
  exact ((sj P pu).mp (((ca q).mp qd).2 P pu ps)).elim (go hx cx xw) (go hy cy yw)

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
