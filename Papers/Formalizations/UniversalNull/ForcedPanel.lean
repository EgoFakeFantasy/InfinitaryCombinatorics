import Formalizations.UniversalNull.CheckedPanel

/-! A single forcing assertion for the whole quotient. All old
conditions and all new regular opens occur under the same anchor. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W N O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {I Q u v : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate ForcesPanel_d / forcesPanel_m (w A R z U B S b) in M using K₀ :=
  ⟪∃ D V k l m n r g, positivePart_sat_l(B,S,z,D,V) ∧ cond_order_sat_l(D,V,D) ∧
    b ∈ D ∧ check_sat_l(b,w,k) ∧ check_sat_l(b,A,l) ∧ check_sat_l(b,R,m) ∧
    check_sat_l(b,z,n) ∧ check_sat_l(b,U,r) ∧ gname_sat_l(D,b,g) ∧
    force_all_anchor_sat_l[⟨sampledQuotient_m (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest, sampledQuotient_m_freeClosed _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl⟩] (rowₛ[g,r,n,m,l,k],D,V,D)⟫
end

theoremₛ force_panel (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S z) (sub : M.MemberSubset U A)
    (hb : M.mem b B) (nz : b ≠ z) (top : ∀ t, M.mem t B → ent t b S)
    (nonempty : ∃ h, M.mem h H) (small : M.CardinalLessOrEqual pairs H w)
    (maps : ∀ h, M.mem h H → Agreement_d pairs A R B S z U U h)
    (law : ∀ a, M.mem a A → ∃ p, Ceiling_d M R U a p ∧ Join_d pairs B S H a p) :
    ForcesPanel_d (M := M) w A R z U B S b := by
  obtain_dep ⟨D,V,part⟩ := positive_part Z B S z
  have ord := part_order Z right (U := B) (fun _ h => h) part
  have bd := (part.1 b).mpr ⟨hb,nz⟩
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf bd w
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf bd A
  obtain_dep ⟨m,cm,nm,_⟩ := zf_check_l M zf bd R
  obtain_dep ⟨n,cn,nn,_⟩ := zf_check_l M zf bd z
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf bd U
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf bd
  refine ⟨D,V,k,l,m,n,r,g,part,ord,bd,ck,cl,cm,cn,cr,ng,?_⟩
  intro d hd ne
  let ρ : Env M 6 := ⟨Surface.sp_cons g (Surface.sp_cons r (Surface.sp_cons n
    (Surface.sp_cons m (Surface.sp_cons l (Surface.sp_cons k Fin.elim0))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases ng.1 (Fin.cases nr (Fin.cases nn
    (Fin.cases nm (Fin.cases nl (Fin.cases nk (fun i => Fin.elim0 i))))))
  apply forces_countable_l ord zf enum onto (sampledQuotient_m (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest)
    (sampledQuotient_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ names hd ne
  intro Ω gen gd ξ val
  have gb := lift_hit Z right part gen gd hb (top d ((part.1 d).mp hd).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gen gb
  have ez := preserves_zfc_l ord Z gen
  let N := extension_l M zf D V D Ω
  let pair := kpair_interpretation_l N ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
  have read := gname_value_l zf ord gen ng (val 0) e chk
  apply (sampledQuotient_sat_l pair ez.1 (ZFC.models_zf_l ez) ξ (.bound 5) (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).mpr
  change SampledQuotient_d pair (ξ.bound 5) (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ew : ξ.bound 5 = e w := qval_unique_l (val 5) (chk w k ck)
  have ea : ξ.bound 4 = e A := qval_unique_l (val 4) (chk A l cl)
  have er : ξ.bound 3 = e R := qval_unique_l (val 3) (chk R m cm)
  have eo : ξ.bound 2 = e z := qval_unique_l (val 2) (chk z n cn)
  have eu : ξ.bound 1 = e U := qval_unique_l (val 1) (chk U r cr)
  rw [ew,ea,er,eo,eu]
  exact checked_sample Z ez e inj full read hw left right sub part gen nonempty small maps law

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
