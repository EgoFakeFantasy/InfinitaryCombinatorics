import CantorSum

/-! Dyadic budgets without an external arithmetic interpretation of the model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Tiny_d / tiny_m (w k X) in M using J :=
  ⟪∃ D, Formula.satisfies_isPowerSet_iff(D,k) ∧ cost_sat_l(w,D,X)⟫

theoremₛ cost_at (h : Tiny_d pairs w k X) (d : pow D k) : Cost_d pairs w D X := by
  obtain_dep ⟨E,e,c⟩ := h
  exact reduce Z c (inc Z fun t ht => (e t).mpr ((d t).mp ht)) (fun _ hx => hx)

theoremₛ soften (h : Tiny_d pairs w k X) (ik : M.MemberSubset i k) (sub : M.MemberSubset Y X) :
    Tiny_d pairs w i Y := by
  obtain_dep ⟨D,d,c⟩ := h
  obtainₛ E,e := ⟪𝒫(i)⟫
  exact ⟨E,e,reduce Z c (inc Z fun t ht =>
    (d t).mpr fun j hj => ik j ((e t).mp ht j hj)) sub⟩

theoremₛ tiny_empty (hw : M.IsOmega w) (k : M.Domain) (empty : ∀ x, ¬ M.mem x X) :
    Tiny_d pairs w k X := by
  obtainₛ D,d := ⟪𝒫(k)⟫
  exact ⟨D,d,zero Z hw D empty⟩

theoremₛ two_slots (hw : M.IsOmega w) (hl : M.mem l w) (kl : M.mem k l)
    (d : pow D k) (e : pow E l) :
    ∃ I J a b, M.mem a I ∧ M.mem b I ∧ a ≠ b ∧ prod J D I ∧ card J E := by
  obtainₛ G,gap := ⟪i ∈ l | i ∉ k⟫
  obtainₛ I,slots := ⟪𝒫(G)⟫
  obtainₛ J,di := ⟪D × I⟫ using pairs
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have oi := (slots o).mpr (fun i hi => (empty i hi).elim)
  have gi := (slots G).mpr (fun _ hi => hi)
  have kg := (gap k).mpr ⟨kl,KP.mem_irrefl_d kp k⟩
  have ne : o ≠ G := fun eq => empty k (eq.symm ▸ kg)
  have kk := ((hw.isOrdinal kp).mem hl).transitive.memberSubset kl
  refine ⟨I,J,o,G,oi,gi,ne,di,?_⟩
  apply reset_bits Z di (fun t ht => (d t).mp ht)
  · intro x y hx hy i hi
    exact ⟨fun h => (((gap i).mp ((slots x).mp hx i h)).2 hi).elim,
      fun h => (((gap i).mp ((slots y).mp hy i h)).2 hi).elim⟩
  intro t x z ht hx p
  exact (e z).mpr (patch_sub p (fun i hi => kk i ((d t).mp ht i hi))
    (fun i hi => ((gap i).mp ((slots x).mp hx i hi)).1))

/-- Pay for a union by spending one extra bit in each summand. -/
theoremₛ pair_cost (hw : M.IsOmega w) (hl : M.mem l w) (kl : M.mem k l)
    (a : Tiny_d pairs w l A) (b : Tiny_d pairs w l B)
    (un : ∀ x, M.mem x C → M.mem x A ∨ M.mem x B) :
    Tiny_d pairs w k C := by
  obtainₛ D,d := ⟪𝒫(k)⟫
  obtainₛ E,e := ⟪𝒫(l)⟫
  obtain_dep ⟨I,J,i,j,hi,hj,ne,di,le⟩ := two_slots Z hw hl kl d e
  obtain_dep ⟨u,hu,ca⟩ := cost_at Z a e
  obtain_dep ⟨v,hv,cb⟩ := cost_at Z b e
  obtain_dep ⟨n,hn,un',vn⟩ := join_nat Z hw hu hv
  refine ⟨D,d,n,hn,?_⟩
  intro m hm nm U W cube wc
  have aux {X Y} (xy : card X Y) (bound : Upper_d pairs E Y U)
      (cover : ∀ x, M.mem x W → M.mem x X ∨ M.mem x Y) : Upper_d pairs D W U := by
    obtainₛ Q,dw := ⟪D × W⟫ using pairs
    obtainₛ R,iy := ⟪I × Y⟫ using pairs
    obtainₛ F,dr := ⟪D × R⟫ using pairs
    obtainₛ G,jy := ⟪J × Y⟫ using pairs
    obtain_dep ⟨V,ey,small⟩ := bound
    exact ⟨Q,dw,trans Z (product Z dw dr (refl Z D) (double Z hi hj ne cover xy iy))
      (trans Z (unassoc Z di jy iy dr) (trans Z (product Z jy ey le (refl Z Y)) small))⟩
  obtain_dep ⟨X,wa⟩ := words Z m A
  obtain_dep ⟨Y,wb⟩ := words Z m B
  have cover x (hx : M.mem x W) : M.mem x X ∨ M.mem x Y := by
    obtain ⟨xc,xm⟩ := (wc x).mp hx
    exact (un x xc).imp (fun h => (wa x).mpr ⟨h,xm⟩) (fun h => (wb x).mpr ⟨h,xm⟩)
  rcases total Z X Y with xy | yx
  · exact aux xy (cb m hm (fun i h => nm i (vn i h)) U Y cube wb) cover
  exact aux yx (ca m hm (fun i h => nm i (un' i h)) U X cube wa)
    (fun x hx => (cover x hx).symm)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
