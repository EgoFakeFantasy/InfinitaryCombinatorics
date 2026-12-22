import Formalizations.UniversalNull.UnaryDiagonal
import Formalizations.UniversalNull.ThickKey
import Formalizations.UniversalNull.CylinderTransport

/-! A cylinder replacement on old points reads the same tail on every
new point. Work with the closed graph defining the spatial lift. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Carries_d / carries_m (w P f k n a l m b) in M using I₀ :=
  ⟪∀ x ∈ P, ∀ y ∈ P, replaces_sat_l(w,P,n,a,m,b,x,y) → point_sat_l(f,k,x,l,y)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Filled_d / filled_m (w k n a r s) bound in M using I₀ :=
  ⟪∃ P U, Formula.satisfies_isPowerSet_iff(P,w) ∧ CantorMass.error_sat_l(w,P,r,U) ∧
    keyDensity_sat_l(w,P,s,k,n,a,U)⟫

include Z in
theoremₛ attach_agree (hw : M.IsOmega w) (hn : M.mem n w) (hm : M.mem m w)
    (ax : Attach_d pairs w n a x u) (ay : Attach_d pairs w n a y v) (ag : Agree_d M m x y) :
    Agree_d M m u v := by
  obtain_dep ⟨l,ln,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hm)
  exact trim (add_ge Z hw hn hm ln) ((agreement Z hw hn hm ln ax ay).mp ag)

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
variable (hw : M.IsOmega w) (py : pow P w)
include Z Z' inj all hw

theoremₛ checked_unary (xu : Unary_d pairs w k x u) :
    Unary_d (pairing Z') (ι w) (ι k) (ι x) (ι u) := by
  obtain_dep ⟨n,hn,sn,a⟩ := xu
  exact ⟨ι n,(mem).mpr hn,(image_successor_iff_l kp Z'.1 ι inj all).mp sn,
    check_attach Z Z' ι inj all hw hn a⟩

theoremₛ checked_approx (hn : M.mem n w) (hm : M.mem m w)
    {x' t' u' : N₀.Domain}
    (tx : Attach_d pairs w n a t x) (xu : Unary_d pairs w k x u)
    (tx' : Attach_d (pairing Z') (ι w) (ι n) (ι a) t' x')
    (xu' : Unary_d (pairing Z') (ι w) (ι k) x' u')
    (ag : Agree_d N₀ (ι m) t' (ι t)) : Agree_d N₀ (ι m) u' (ι u) := by
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have xa := attach_agree Z' nat ((mem).mpr hn) ((mem).mpr hm) tx'
    (check_attach Z Z' ι inj all hw hn tx) ag
  obtain_dep ⟨l,hl,sl,ax⟩ := checked_unary Z Z' ι inj all hw xu
  obtain_dep ⟨i,_,si,ay⟩ := xu'
  have eq := si.eq Z'.1 sl
  subst i
  exact attach_agree Z' nat hl ((mem).mpr hm) ay ax xa

include py in
theoremₛ carry_new (hk : M.mem k w) (hl : M.mem l w) (hn : M.mem n w) (hm : M.mem m w)
    (fp : Pieces_d pairs w P X N f) (act : UnaryAction_d pairs w P f h)
    (carry : Carries_d pairs w P f k n a l m b)
    {P' h' t' x' y' u' v' : N₀.Domain} (ext : Extends_d N₀ (ι w) P' (ι h) h')
    (hu : N₀.mem u' P') (hv : N₀.mem v' P')
    (tx' : Attach_d (pairing Z') (ι w) (ι n) (ι a) t' x')
    (ty' : Attach_d (pairing Z') (ι w) (ι m) (ι b) t' y')
    (xu' : Unary_d (pairing Z') (ι w) (ι k) x' u')
    (yv' : Unary_d (pairing Z') (ι w) (ι l) y' v') :
    Entry_d N₀ u' v' h' := by
  refine (ext u' v').mpr ⟨hu,hv,?_⟩
  intro i' hi' j' hj'
  obtain_dep ⟨i,hi,rfl⟩ := (all w i').mp hi'
  obtain_dep ⟨j,hj,rfl⟩ := (all w j').mp hj'
  obtain_dep ⟨d,hd,di,dj⟩ := join_nat Z hw hi hj
  obtain_dep ⟨t,ht,ag⟩ := old_prefix Z Z' ι inj all hw (checked_law Z Z' ι inj all hw py).1 py t' hd
  obtain_dep ⟨x,hx,tx⟩ := attach Z hw py hn a t
  obtain_dep ⟨y,hy,ty⟩ := attach Z hw py hm b t
  obtain_dep ⟨u,hu,xu⟩ := unary_make Z hw py hk x
  obtain_dep ⟨v,hv,yv⟩ := unary_make Z hw py hl y
  have uv := send_code Z hw py fp act hu hv hk hl hx hy xu yv (carry x hx y hy ⟨t,ht,tx,ty⟩)
  exact ⟨ι u,ι v,(edge u v h).mp uv,
    checked_approx Z Z' ι inj all hw hn hi tx xu tx' xu' (trim ((subset_iff ι inj all).mpr di) (flip ag)),
    checked_approx Z Z' ι inj all hw hm hj ty yv ty' yv' (trim ((subset_iff ι inj all).mpr dj) (flip ag))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
