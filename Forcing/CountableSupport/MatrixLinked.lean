import MatrixChain

/-! Absolute linked colourings and the chain condition of an iterand. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

/- Internal σ-linkedness. The colouring lives in the same model
as the order, and the linkedness test is absolute for its image. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Linked_d / linked_m (w A T) in M using I :=
  ⟪∃ f, Formula.satisfies_isFunctionFromTo_iff(f,A,w) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ n ∈ w, entry_sat_l(x,n,f) → entry_sat_l(y,n,f) → cmp_sat_l(A,T,A,x,y)⟫

theoremₛ countable_linked (pre : Preord_d M A T) (size : card A w) : Linked_d pairs w A T := by
  obtain_dep ⟨f,fn,inj⟩ := size
  refine ⟨f,fn,?_⟩
  intro x hx y hy n _ xn yn
  have eq := inj x y n xn yn
  subst y
  exact ⟨x,⟨hx,nz Z hx,pre.1 x hx⟩,pre.1 x hx⟩

theoremₛ linked_ccc (h : Linked_d pairs w A T) : Ccc_d M pairs w A T A := by
  obtain_dep ⟨f,fn,link⟩ := h
  intro X ant
  obtainₛ g,fg,edge := ⟪x ∈ X ↦ n ∈ w | entry_sat_l(x,n,f)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨n,_,xn⟩ := fn.2.2 x (ant.1 x hx).1
    exact ⟨n,xn⟩
  case unique => exact fun x _ => fn.1.2 x
  case bound => exact fun _ _ _ xn => fn.output_mem_of_pairMember xn
  refine ⟨g,fg,?_⟩
  intro x y n xn yn
  obtain ⟨hx,a⟩ := (edge x n).mp xn
  obtain ⟨hy,b⟩ := (edge y n).mp yn
  exact ant.2 x y hx hy (link x (ant.1 x hx).1 y (ant.1 y hy).1 n (fn.output_mem_of_pairMember a) a b)

theoremₛ image_linked {L : Structure.{u}} (z : L.Models ZFC) (ι : M.Domain → L.Domain)
    (inj : Function.Injective ι) (full : ∀ a y, L.mem y (ι a) ↔ ∃ p, M.mem p a ∧ ι p = y)
    (h : Linked_d pairs w A T) :
    Linked_d (kpair_interpretation_l L z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z))))
      (ι w) (ι A) (ι T) := by
  obtain_dep ⟨f,fn,link⟩ := h
  refine ⟨ι f,image_function_l ι inj full fn,?_⟩
  intro a ha b hb n hn an bn
  obtain ⟨x,hx,rfl⟩ := (full A a).mp ha
  obtain ⟨y,hy,rfl⟩ := (full A b).mp hb
  obtain ⟨k,hk,rfl⟩ := (full w n).mp hn
  have edge := image_entry_iff_l ι inj full (KP.exists_pair kp) z.1
  exact (image_cmp_l zf z.1 ι inj full).mpr
    (link x hx y hy k hk ((edge _ _ _).mpr an) ((edge _ _ _).mpr bn))

/-- Test the chain condition against *all* antichains in the
prefix extension, using an actual bound in that extension. -/
theoremₛ ccc_of_read (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : order B R B) (hb : M.mem b B) (na : Name_d M B A) (nt : Name_d M B T)
    (read : ∀ G, ∀ g : Generic_d M B R B G, G b → ∀ a s : (extension_l M zf B R B G).Domain,
      Qval_d M B R B G A a → Qval_d M B R B G T s →
      let L := extension_l M zf B R B G
      let z := preserves_zfc_l O Z g
      ∃ m, L.IsOmega m ∧ Ccc_d L
        (kpair_interpretation_l L z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))) m a s a) :
    Forces_d M B R B chainBody (ord_env_l M A T) b := by
  have ok : ∀ v : Term 2, Name_d M B (v.eval (ord_env_l M A T)) := by
    intro v
    cases v with
    | free _ => exact nt
    | bound j => exact Fin.cases na (fun _ => nt) j
  apply test_regular Z enum onto O (forces_regular_l O zf chainBody _ ok) hb
  intro G gen gb
  let L := extension_l M zf B R B G
  have z := preserves_zfc_l O Z gen
  let I := kpair_interpretation_l L z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := G) na
  obtain_dep ⟨s,vs⟩ := name_value_l (R := R) (z := B) (U := G) nt
  exact (forcing_closed_truth_l zf O gen chainBody chainClosed (ord_env_l M A T)
    (ord_env_l L a s) (Fin.cases va (Fin.cases vs (fun j => Fin.elim0 j)))).mpr
    ((ccc_exists_sat_l I z.1 (ord_env_l L a s) .newest (.bound 1)).mpr (read G gen gb a s va vs))

end Matrix
end InfinitaryCombinatorics.CountableSupport
