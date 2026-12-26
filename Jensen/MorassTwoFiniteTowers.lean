import MorassTwoTowerStep
import MorassStart

/-! # Towers of every internally finite height

The induction takes place on the least inductive set of the given
model. Its members need not be standard. Use the ordinary two-row
lower start and an upper table with just one cell.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate HasTower_d / morassTwoHasTower_m (κ j) in M using I :=
  ⟪∃ D N U H a, Tower_d(κ,D,N,U,H,j,a)⟫

set_predicate FiniteTowersLaw_d / morassTwoFiniteTowersLaw_m () in M using I :=
  ⟪∀ ω κ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → ∀ j ∈ ω, HasTower_d(κ,j)⟫

end

theoremₛ start_tower (base : Base Z ω κ) :
    ∃ e D N U H, (∀ x, ¬ M.mem x e) ∧ Tower_d (pairs Z) κ D N U H e H := by
  obtain ⟨e,H,U,zero,he,st,c,n,_⟩ := base.start
  obtain ⟨N,_,nh⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) st.ord
  obtain ⟨D,_,_,_,_,low,small,_⟩ := st.successor base he nh n c he.predecessor_mem
  have eq : ∀ {x}, M.mem x H → x = e := by
    intro x xh
    rcases pred_cases Z he xh with d|l
    · exact d
    exact (zero _ l).elim
  refine ⟨e,D,N,U,H,zero,n _ he.predecessor_mem _ _ c,nh,low.diag,small,st.ord,he,
    ⟨st.diag.1,?_⟩,⟨e,c⟩,?_,?_⟩
  · intro j jh _ _ b
    obtain rfl := eq jh
    obtain ⟨rfl,rfl⟩ := st.diag.1.eq he.predecessor_mem c b
    exact ⟨st.ord,⟨_,he.predecessor_mem⟩,fun _ m => (zero _ m).elim,
      fun _ m => (zero _ m).elim,fun _ m => (zero _ m).elim,fun l => by
        obtain ⟨_,m⟩ := l.2.1
        exact (zero _ m).elim⟩
  · intro j jh _ _ b
    obtain rfl := eq jh
    exact (st.diag.1.eq he.predecessor_mem b c).1.symm ▸ nh.predecessor_mem
  intro j jh _ _ _ _ ij
  exact (zero _ (eq jh ▸ ij)).elim

theoremₛ Tower_d.entrance (tower : Tower_d (pairs Z) κ D N U H j a)
    (base : Base Z ω κ) : ∃ i t, Map_d D i a t := by
  obtain ⟨ak,na,d,_,_,hj,s,⟨_,c⟩,_⟩ := tower
  obtain ⟨i,ia⟩ := (s.2 _ hj.predecessor_mem _ _ c).2.1
  have st : Stage Z D N := ⟨KP.successor_isOrdinal (ZF.modelsKP Z) (base.ord.mem ak) na,d⟩
  obtain ⟨_,_,ca⟩ := st.cell na.predecessor_mem
  obtain ⟨x,xw⟩ := (st.row na.predecessor_mem ca).2.1
  obtain ⟨_,f,m,_⟩ := st.reaches na.predecessor_mem i ia x ⟨_,_,ca,xw⟩
  exact ⟨i,f,m⟩

theoremₛ HasTower_d.next (h : HasTower_d (pairs Z) κ j) (base : Base Z ω κ)
    (r : M.SuccessorOf k j) : HasTower_d (pairs Z) κ k := by
  obtain ⟨D,N,U,H,a,s⟩ := h
  obtain ⟨_,_,p⟩ := s.entrance base
  obtain ⟨E,K,T,L,b,_,step⟩ := s.step base p
  have hj := s.2.2.2.2.2.1
  obtain rfl := same_successor Z hj r
  exact ⟨E,K,T,L,b,step.2.2.2⟩

theoremₛ finite_towers (base : Base Z ω κ) (jw : M.mem j ω) : HasTower_d (pairs Z) κ j := by
  let I := pairs Z
  obtainₛ X, read := ⟪n ∈ ω | HasTower_d(κ,n)⟫ using I
  suffices ind : M.IsInductive X from ((read j).mp (base.hw.2 X ind j jw)).2
  constructor
  · obtain ⟨e,D,N,U,H,zero,tower⟩ := start_tower base
    obtain ⟨x,empty,xw⟩ := base.hw.1.1
    have eq : x = e := Z.1.eq_of_same_members _ _
      fun y => ⟨fun m => (empty y m).elim,fun m => (zero y m).elim⟩
    exact ⟨e,zero,(read _).mpr ⟨eq ▸ xw,D,N,U,H,H,tower⟩⟩
  intro n nx
  obtain ⟨nw,h⟩ := (read n).mp nx
  obtain ⟨k,r,kw⟩ := base.hw.1.2 _ nw
  exact ⟨k,r,(read _).mpr ⟨kw,h.next base r⟩⟩

def finiteTowers : Sentence := ⟨morassTwoFiniteTowersLaw_m,morassTwoFiniteTowersLaw_m_freeClosed⟩

theoremₛ finiteTowers_models (h : M.Models ZFC) : M.SatisfiesSentence finiteTowers := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFiniteTowersLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ hw wk reg j jw
  exact finite_towers (show Base Z ω κ from ⟨h,hw,wk,reg⟩) jw

theoremₛ finiteTowers_derives : Derives ZFC finiteTowers :=
  of_models (.zf .extensionality) fun _ => finiteTowers_models

theoremₛ finiteTowers_in_L_derives : Derives ZF (inL finiteTowers) :=
  in_L _ fun _ h => finiteTowers_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
