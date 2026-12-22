import Formalizations.UniversalNull.ProfileBounds

/-! Existence of the mean by maximizing the lower endpoint. All
witnesses and all quantification over grids are inside the model. -/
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
open Mesh
namespace Average
variable {k₀ k₁ m₀ m₁ n₀ n₁ pf₀ pf₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}

variable (hw : M.IsOmega w) (tr : Trials_d pairs w J I H) (pf : Profile_d pairs w J f)
include hw tr pf

theoremₛ largest_exists (n : Mesh Z hw) :
    ∃ k, M.mem k w ∧ Largest_d pairs w H f n.val k := by
  let N := n.val
  let S := (n+1).val
  obtainₛ B,cut := ⟪k ∈ S | eligible_sat_l(w,H,f,N,k)⟫ using pairs
  have sub : M.MemberSubset B S := fun k h => ((cut k).mp h).1
  have has : ∃ k, M.mem k B := by
    refine ⟨_,(cut (0 : Mesh Z hw).val).mpr ⟨(Mesh.lt_iff _ _).mp (lt_of_le_of_lt n.nonneg
      (grows n Mesh.one_pos)),(bound_index n 0).mpr n.nonneg,?_⟩⟩
    intro m hm
    refine ⟨I,tr.2.1.2.1,?_⟩
    intro D hd
    obtain ⟨dj,fd,_⟩ := tr.1 _ hd
    apply (scaled_iff Z pf n 0 ⟨m,hm⟩ dj fd).mpr
    rw [zero_mul,zero_mul]
    exact Mesh.nonneg _
  obtain ⟨k,hk,high⟩ := ZF.finite_max_l pairs zf hw (n+1).cardinal.1
    (ZF.finite_subset_l pairs zf (n+1).small sub) sub has
  refine ⟨k,(hw.isOrdinal kp).transitive S (n+1).mem k (sub _ hk),((cut _).mp hk).2,?_⟩
  intro l hl
  refine high l ((cut l).mpr ⟨(Mesh.succ n l).mpr ?_,hl⟩)
  rcases hl.1 with lt | rfl
  · exact .inl lt
  exact .inr fun _ => Iff.rfl

theoremₛ mean_exists : ∃ r, Mean_d pairs w H f r := by
  obtainₛ r,fr,read := ⟪n ∈ w ↦ k ∈ w | largest_sat_l(w,H,f,n,k)⟫ using pairs
  case total =>
    intro n hn
    obtain ⟨k,_,h⟩ := largest_exists Z hw tr pf ⟨n,hn⟩
    exact ⟨k,h⟩
  case bound =>
    intro n k hn h
    exact h.1.1.elim ((hw.isOrdinal kp).transitive _ hn _) (fun e => e.symm ▸ hn)
  case unique =>
    intro n hn k l a b
    have mem i (h : Largest_d pairs w H f n i) : M.mem i w :=
      h.1.1.elim ((hw.isOrdinal kp).transitive n hn i) (fun e => e.symm ▸ hn)
    let x : Mesh Z hw := ⟨k,mem _ a⟩
    let y : Mesh Z hw := ⟨l,mem _ b⟩
    exact congrArg Mesh.val (le_antisymm ((bound_index y x).mp (b.2 _ a.1))
      ((bound_index x y).mp (a.2 _ b.1)))
  exact ⟨r,fr,fun n k h => ((read _ _).mp h).2⟩

theoremₛ smaller_ratio {n k u t : Mesh Z hw} (hn : 0 < n) (tu : t ≤ u) (le : t*n ≤ k*u)
    (h : Eligible_d pairs w H f n.val k.val) : Eligible_d pairs w H f u.val t.val := by
  refine ⟨(bound_index _ _).mpr tu,?_⟩
  intro j hj
  let m : Mesh Z hw := ⟨j,hj⟩
  obtain ⟨W,wh,ok⟩ := h.2 _ hj
  refine ⟨W,wh,?_⟩
  intro D dw
  obtain ⟨dj,fd,_⟩ := tr.1 _ (tr.2.1.1 W wh D dw)
  have a := (scaled_iff Z pf n k m dj fd).mp (ok D dw)
  apply (scaled_iff Z pf u t m dj fd).mpr
  apply le_of_mul_le_mul_right _ hn
  let b := total Z pf m dj fd + size Z hw fd
  calc
    _ = (t*n)*(m*size Z hw fd) := by ac_rfl
    _ ≤ (k*u)*(m*size Z hw fd) := mul_le_mul_of_nonneg_right le (Mesh.nonneg _)
    _ = k*m*size Z hw fd*u := by ac_rfl
    _ ≤ n*b*u := mul_le_mul_of_nonneg_right a u.nonneg
    _ = _ := by dsimp [b]; ac_rfl

theoremₛ mean_real (mr : Mean_d pairs w H f r) : UnitReal_d pairs w r := by
  have bound (n k : Mesh Z hw) (h : ent n.val k.val r) : k ≤ n :=
    (bound_index n k).mp (mr.2 _ _ h).1.1
  apply real_of_bounds Z hw mr.1 bound
  intro n k m l nk ml
  have kn := bound n k nk
  rcases n.nonneg.eq_or_lt with e|hn
  · subst n
    have ek := le_antisymm kn k.nonneg
    rw [ek,zero_mul,mul_zero]
  apply le_of_not_gt
  intro lt
  have lm : l+1 ≤ m := le_of_not_gt (fun h => lt.not_ge
    (by rw [mul_comm k]; exact mul_le_mul h.le kn k.nonneg (Mesh.nonneg _)))
  have test := smaller_ratio Z hw tr pf (k := k) hn lm lt.le (mr.2 _ _ nk).1
  exact (grows l Mesh.one_pos).not_ge ((bound_index l (l+1)).mp ((mr.2 m.val l.val ml).2 _ test))

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
