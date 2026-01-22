{-# OPTIONS --safe #-}

module Empty where

open import Base

private
  variable
    ℓ : Level


module _ {C : ⊥ᵒ {ℓ} ． → ityp ℓ} where
  ⊥E : (a : ⊥ᵒ ．) → C a → C a
  ⊥E _ c = c


module _  {Δ : sply ℓ} where
  ⊥ᵒExpl : {a : ⊥ᵒ {ℓ} ．} {C : ⊥ᵒ ⇒ ltyp} {c : C a ．}
    → Δ ⊩ a ∶ ⊥ᵒ
    → Δ ⊩ c ∶ C a
  ⊥ᵒExpl {a = ()}


