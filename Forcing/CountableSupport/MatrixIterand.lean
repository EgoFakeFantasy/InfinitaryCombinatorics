import MatrixShared

/-! Recognizing named iterands by their interpretations. -/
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

noncomputable def topBody : Formula 1 3 := top_m (.bound 1) (.bound 2) .newest
theorem topClosed : topBody.FreeClosed := top_m_freeClosed _ _ _ rfl rfl rfl

variable (M : Structure.{u}) in
attribute [local simp] topClosed in
set_predicate TopCheck_d / topCheck_m (B R b A T t) in M
    using (3 : Nat), topBody, topClosed satisfies topCheck_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[t,A,T],B,R,B,b,T)⟫

theoremₛ topCheck_sat_l (M : Structure.{u}) (hE : Extensional M) {n}
    (ρ : Env M n) (B R b A T t : Term n) :
    Formula.satisfies ρ (topCheck_m B R b A T t) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) topBody
        (top_env_l (A.eval ρ) (T.eval ρ) (t.eval ρ)) (b.eval ρ) := by
  simp only [topCheck_read_l M hE,TopCheck_d]
  apply forces_env_l hE topBody topClosed
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))

variable (M : Structure.{u}) in
set_predicate Named_d / named_m (B R b A T t) in M :=
  ⟪name_sat_l(B,A) ∧ name_sat_l(B,T) ∧ name_sat_l(B,t) ∧
    preCheck_sat_l(B,R,b,A,T) ∧ topCheck_sat_l(B,R,b,A,T,t)⟫

include Z in
theoremₛ image_top {L : Structure.{u}} (z : L.Models ZFC) (ι : M.Domain → L.Domain)
    (inj : Function.Injective ι) (full : ∀ a y, L.mem y (ι a) ↔ ∃ p, M.mem p a ∧ ι p = y)
    (top : Top_d (M := M) A T t) : Top_d (M := L) (ι A) (ι T) (ι t) := by
  refine ⟨(image_member_l ι inj full).mpr top.1,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (full A y).mp hy
  exact (image_entry_iff_l ι inj full (KP.exists_pair kp) z.1 x t T).mp (top.2 x hx)

theoremₛ read_named (O : order B R B) (gen : Generic_d M B R B Ω)
    (gb : Ω b) (h : Named_d M B R b A T t)
    {a s y : (extension_l M zf B R B Ω).Domain} (va : Qval_d M B R B Ω A a)
    (vs : Qval_d M B R B Ω T s) (vy : Qval_d M B R B Ω t y) :
    Preord_d (extension_l M zf B R B Ω) a s ∧ Top_d (M := extension_l M zf B R B Ω) a s y := by
  let L := extension_l M zf B R B Ω
  have z := preserves_zfc_l O Z gen
  have h₁ := (forcing_closed_truth_l zf O gen preBody preClosed (ord_env_l M A T)
    (ord_env_l L a s) (Fin.cases va (Fin.cases vs (fun j => Fin.elim0 j)))).mp
      ⟨b,gb,h.2.2.2.1⟩
  have h₂ := (forcing_closed_truth_l zf O gen topBody topClosed (top_env_l A T t)
    (top_env_l (M := L) a s y) (Fin.cases vy (Fin.cases va (Fin.cases vs (fun j => Fin.elim0 j))))).mp
      ⟨b,gb,h.2.2.2.2⟩
  exact ⟨(preord_sat_l z.1 (ord_env_l L a s) .newest (.bound 1)).mp h₁,
    (top_sat_l z.1 (top_env_l (M := L) a s y) (.bound 1) (.bound 2) .newest).mp h₂⟩

/-- A single criterion for certifying the three actual names
against all prefix generics, with no restriction on their values. -/
theoremₛ named_of_read (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : order B R B) (hb : M.mem b B) (na : Name_d M B A) (nt : Name_d M B T)
    (ny : Name_d M B t)
    (read : ∀ G, Generic_d M B R B G → G b → ∀ a s y : (extension_l M zf B R B G).Domain,
      Qval_d M B R B G A a → Qval_d M B R B G T s → Qval_d M B R B G t y →
      Preord_d (extension_l M zf B R B G) a s ∧ Top_d (M := extension_l M zf B R B G) a s y) :
    Named_d M B R b A T t := by
  have ok : ∀ v : Term 2, Name_d M B (v.eval (ord_env_l M A T)) := by
    intro v
    cases v with
    | free _ => exact nt
    | bound j => exact Fin.cases na (fun _ => nt) j
  have more : ∀ v : Term 3, Name_d M B (v.eval (top_env_l A T t)) := by
    intro v
    cases v with
    | free _ => exact nt
    | bound j => exact Fin.cases ny (fun i => ok (.bound i)) j
  refine ⟨na,nt,ny,?_,?_⟩
  · apply test_regular Z enum onto O (forces_regular_l O zf preBody _ ok) hb
    intro G gen gb
    let L := extension_l M zf B R B G
    obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := G) na
    obtain_dep ⟨s,vs⟩ := name_value_l (R := R) (z := B) (U := G) nt
    obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := G) ny
    have h := (read G gen gb a s y va vs vy).1
    exact (forcing_closed_truth_l zf O gen preBody preClosed (ord_env_l M A T)
      (ord_env_l L a s) (Fin.cases va (Fin.cases vs (fun j => Fin.elim0 j)))).mpr
      ((preord_sat_l (preserves_zfc_l O Z gen).1 (ord_env_l L a s) .newest (.bound 1)).mpr h)
  apply test_regular Z enum onto O (forces_regular_l O zf topBody _ more) hb
  intro G gen gb
  let L := extension_l M zf B R B G
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := G) na
  obtain_dep ⟨s,vs⟩ := name_value_l (R := R) (z := B) (U := G) nt
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := G) ny
  have h := (read G gen gb a s y va vs vy).2
  exact (forcing_closed_truth_l zf O gen topBody topClosed (top_env_l A T t)
    (top_env_l (M := L) a s y) (Fin.cases vy (Fin.cases va (Fin.cases vs (fun j => Fin.elim0 j))))).mpr
    ((top_sat_l (preserves_zfc_l O Z gen).1 (top_env_l (M := L) a s y) (.bound 1) (.bound 2) .newest).mpr h)

end Matrix
end InfinitaryCombinatorics.CountableSupport
