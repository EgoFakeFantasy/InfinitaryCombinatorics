import PreliminaryCover

/-! Check the two ordinal orders and turn a semantic cone into a forcing assertion. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
theoremₛ ordered_line (reg : M.IsRegularCardinal pairs α) (lt : M.mem τ α)
    (line : Cones.Line_d M α E) : Preord_d M α E ∧ Strong_d pairs τ α E := by
  refine ⟨⟨fun i hi => (Cones.line_read Z line hi hi).mpr (.inl rfl),?_⟩,
    (Cones.line_index Z reg line).1 τ lt⟩
  intro i j k hi hj hk ij jk
  rcases (Cones.line_read Z line hi hj).mp ij with rfl | a
  · exact jk
  rcases (Cones.line_read Z line hj hk).mp jk with rfl | b
  · exact ij
  exact (Cones.line_read Z line hi hk).mpr (.inr ((reg.1.1.mem hk).transitive j b i a))

variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC)
    (e : M.Domain → K₀.Domain) (inj : Function.Injective e)
    (full : ∀ a y, K₀.mem y (e a) ↔ ∃ z, M.mem z a ∧ e z = y)
include Z C₀ inj full in
theoremₛ image_line (line : Cones.Line_d M α E) : Cones.Line_d K₀ (e α) (e E) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := (full α x).mp hx
  obtain ⟨j,hj,rfl⟩ := (full α y).mp hy
  refine (image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1 i j E).symm.trans
    ((Cones.line_read Z line hi hj).trans (or_congr ?_ (image_member_l e inj full).symm))
  exact ⟨fun h _ => h ▸ Iff.rfl,fun h => inj (C₀.1.eq_of_same_members _ _ h)⟩

variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj O hb top

include Z in
theoremₛ on_of {ψ : BinarySchema 1} (all : InAll Z ψ b D V c N L S E) :
    On_d (M := M) ψ D V b c N L S E := by
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb c
  obtain_dep ⟨n,cn,nn,_⟩ := zf_check_l M zf hb N
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb L
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf hb E
  refine ⟨a,n,l,s,r,ca,cn,cl,cs,cr,fun p hp ne => ?_⟩
  apply forces_countable_l O zf enum surj
    (realCone_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (realCone_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl)
    (⟨Surface.sp_cons r (Surface.sp_cons s (Surface.sp_cons l (Surface.sp_cons n
      (Surface.sp_cons a Fin.elim0)))),fun _ => D⟩ : Env M 5)
    (Fin.cases nr (Fin.cases ns (Fin.cases nl (Fin.cases nn (Fin.cases na
      (fun i => Fin.elim0 i)))))) hp ne
  intro G gen gp ξ val
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  have en : ξ.bound 3 = e N := qval_unique_l (val 3) (chk N n cn)
  have el : ξ.bound 2 = e L := qval_unique_l (val 2) (chk L l cl)
  have es : ξ.bound 1 = e S := qval_unique_l (val 1) (chk S s cs)
  have er : ξ.bound 0 = e E := qval_unique_l (val 0) (chk E r cr)
  apply (realCone_sat_l (pairing ez) ψ ez.1 ξ (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).mpr
  change RealCone_d _ ψ (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ea : ξ.bound 4 = e c := qval_unique_l (val 4) (chk c a ca)
  rw [ea,en,el,es,er]
  exact all G gen e chk full inj ez

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
