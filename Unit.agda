{-# OPTIONS --safe #-}
module Unit where

open import Base

private
  variable
    ℓ ℓ' : Level



⊤ᵒI : (◇ ⊩ tt ∶ ⊤ᵒ {ℓ})
⊤ᵒI = id ◇

module _ {C : ⊤ᵒ {ℓ} ． → ityp ℓ} where
  ⊤E : (a : ⊤ᵒ ．) → (c : C tt) → C a
  ⊤E _ c = c

module morecomplicated {C : ⊤ᵒ ⇒ ltyp} {Δ₀ Δ₁ : sply ℓ} {a : ⊤ᵒ ．} {c : C tt ．} where
  ⊤ᵒE :
    Δ₀ ⊩ a ∶ ⊤ᵒ
    → Δ₁ ⊩ c ∶ C tt
    → Δ₀ ⨾ Δ₁ ⊩ ⊤E a c ∶ C a
  ⊤ᵒE δ₀ δ₁ = δ₁ ∘ (unitl Δ₁ ∘ δ₀ ⨾ᶠ id Δ₁)

module _ {C : ⊤ᵒ ⇒ ltyp} {Δ : sply ℓ} {a : ⊤ᵒ ．} {c : C tt ．} where
  ⊤ᵒE : ◇ ⊩ a ∶ ⊤ᵒ 
    → Δ ⊩ c ∶ C tt
    → Δ ⊩ ⊤E a c ∶ C a
  ⊤ᵒE δ₀ δ₁ = δ₁



